import CyclicAtoms.Defs

namespace CyclicAtoms.Chemistry

def decideExistsFin : (n : Nat) → (p : Fin n → Prop) →
    [DecidablePred p] → Decidable (∃ i, p i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, p, _ =>
      if h0 : p ⟨0, Nat.zero_lt_succ n⟩ then
        isTrue ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
      else match decideExistsFin n (fun i => p i.succ) with
        | isTrue h => isTrue (Exists.elim h (fun i hi => ⟨i.succ, hi⟩))
        | isFalse h => isFalse fun ⟨⟨i, hi⟩, hp⟩ => match i with
            | 0 => h0 hp
            | k + 1 => h ⟨⟨k, Nat.lt_of_succ_lt_succ hi⟩, hp⟩

instance (n : Nat) (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) := decideExistsFin n p

/-- Counts of 3-, 5- and 7-atoms. Reactions do not identify geometric isomers. -/
structure Formula where
  n3 : Nat
  n5 : Nat
  n7 : Nat
  deriving DecidableEq, BEq, Repr

def inventory (molecules : List Formula) : Formula :=
  molecules.foldl (fun total m =>
    ⟨total.n3 + m.n3, total.n5 + m.n5, total.n7 + m.n7⟩) ⟨0, 0, 0⟩

structure Reaction where
  inputs : List Formula
  outputs : List Formula
  deriving Repr

def smallSide (catalog : List Formula) (side : List Formula) : Bool :=
  decide (1 ≤ side.length ∧ side.length ≤ 2) && side.all catalog.contains

/-- Closed-endpoint reaction rule: 1 or 2 molecules on each side with matching element totals. -/
def validReaction (catalog : List Formula) (r : Reaction) : Bool :=
  smallSide catalog r.inputs && smallSide catalog r.outputs &&
    decide (inventory r.inputs = inventory r.outputs)

def removeOne (m : Formula) : List Formula → Option (List Formula)
  | [] => none
  | a :: rest => if m = a then some rest else
      match removeOne m rest with
      | none => none
      | some remaining => some (a :: remaining)

/-- Repeated inputs are consumed repeatedly: X+X requires two copies of X. -/
def consume : List Formula → List Formula → Option (List Formula)
  | [], stock => some stock
  | m :: rest, stock =>
      match removeOne m stock with
      | none => none
      | some remaining => consume rest remaining

structure Plan where
  initial : List Formula
  steps : List Nat
  deriving Repr

def execute (catalog : List Formula) (reactions : List Reaction) :
    List Nat → List Formula → Option (List Formula)
  | [], stock => some stock
  | i :: rest, stock =>
      match reactions[i]? with
      | none => none
      | some r => if validReaction catalog r then
          match consume r.inputs stock with
          | none => none
          | some remaining => execute catalog reactions rest (r.outputs ++ remaining)
        else none

/-- Check that a finite batch uses only allowed feeds and produces `target`. -/
def checkPlan (catalog : List Formula) (reactions : List Reaction)
    (feeds : List Formula) (target : Formula) (p : Plan) : Bool :=
  p.initial.all feeds.contains &&
    match execute catalog reactions p.steps p.initial with
    | none => false
    | some stock => stock.contains target

def Synthesizable (catalog : List Formula) (reactions : List Reaction)
    (feeds : List Formula) (target : Formula) : Prop :=
  ∃ p : Plan, checkPlan catalog reactions feeds target p = true

/-- Finite coordinate lines on the 105-site CRT grid (35 3-lines, 21 5-lines, 15 7-lines). -/
abbrev Line := Fin 71

def lineElement (a : Line) : Nat :=
  if a.val < 35 then 3 else if a.val < 56 then 5 else 7

def lineOffset (a : Line) : Nat :=
  if a.val < 35 then a.val else if a.val < 56 then a.val - 35 else a.val - 56

def linePeriod (a : Line) : Nat :=
  if a.val < 35 then 35 else if a.val < 56 then 21 else 15

def covers (a : Line) (site : Fin 105) : Bool :=
  site.val % linePeriod a == lineOffset a

def overlaps (a b : Line) : Bool :=
  if lineElement a == lineElement b then lineOffset a == lineOffset b else
    if lineElement a + lineElement b == 8 then lineOffset a % 7 == lineOffset b % 7
    else if lineElement a + lineElement b == 10 then lineOffset a % 5 == lineOffset b % 5
    else lineOffset a % 3 == lineOffset b % 3

def gridFormula (atoms : List Line) : Formula :=
  ⟨(atoms.filter (fun a => lineElement a == 3)).length,
   (atoms.filter (fun a => lineElement a == 5)).length,
   (atoms.filter (fun a => lineElement a == 7)).length⟩

def pairedGrid (atoms : List Line) : Bool :=
  (List.range 105).all (fun x =>
    let n := (atoms.filter (fun a => x % linePeriod a == lineOffset a)).length
    n == 0 || n == 2)

def connectedSearch (atoms : List Line) : Nat → List Nat → Bool
  | 0, reached => reached.length == atoms.length
  | fuel + 1, reached => if reached.length == atoms.length then true else
      connectedSearch atoms fuel ((List.range atoms.length).filter (fun i =>
        reached.contains i || reached.any (fun j =>
          overlaps (atoms.getD i ⟨0, by decide⟩) (atoms.getD j ⟨0, by decide⟩))))

/-- Graph search from vertex zero; fuel `n` permits paths of length `n`. -/
def moleculeOnGrid (atoms : List Line) : Bool :=
  decide (0 < atoms.length) && pairedGrid atoms && connectedSearch atoms atoms.length [0]

/-- Formula from the weights of the three parity-bit lists. -/
def parityFormula (a : Fin 2) (b : Fin 6) (c : Fin 8) : Formula :=
  ⟨b.val * (7 - c.val) + (5 - b.val) * c.val,
   a.val * (7 - c.val) + (3 - a.val) * c.val,
   a.val * (5 - b.val) + (3 - a.val) * b.val⟩

def threeElements (m : Formula) : Prop := 0 < m.n3 ∧ 0 < m.n5 ∧ 0 < m.n7

instance (m : Formula) : Decidable (threeElements m) := by
  unfold threeElements
  infer_instance

end CyclicAtoms.Chemistry
