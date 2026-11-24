import CyclicAtoms.Elementary
import CyclicAtoms.UniversalSynthesis

namespace CyclicAtoms.PrimeGrid

attribute [local instance] Classical.propDecidable

abbrev Site (p q r : ℕ) := Fin p × Fin q × Fin r

inductive Line (p q r : ℕ)
  | pLine (y : Fin q) (z : Fin r)
  | qLine (x : Fin p) (z : Fin r)
  | rLine (x : Fin p) (y : Fin q)
  deriving DecidableEq, Fintype

def covers {p q r : ℕ} : Line p q r → Site p q r → Prop
  | .pLine y z, s => s.2.1 = y ∧ s.2.2 = z
  | .qLine x z, s => s.1 = x ∧ s.2.2 = z
  | .rLine x y, s => s.1 = x ∧ s.2.1 = y

instance {p q r : ℕ} (l : Line p q r) (s : Site p q r) : Decidable (covers l s) := by
  cases l <;> unfold covers <;> infer_instance

def element {p q r : ℕ} : Line p q r → ℕ
  | .pLine _ _ => p
  | .qLine _ _ => q
  | .rLine _ _ => r

noncomputable def counts {p q r : ℕ} (S : Finset (Line p q r)) : UniversalSynthesis.Formula := by
  classical
  exact ![(S.filter (fun l => match l with | .pLine _ _ => True | _ => False)).card,
    (S.filter (fun l => match l with | .qLine _ _ => True | _ => False)).card,
    (S.filter (fun l => match l with | .rLine _ _ => True | _ => False)).card]

def Paired {p q r : ℕ} (S : Finset (Line p q r)) : Prop :=
  ∀ s : Site p q r, (S.filter (fun l => covers l s)).card = 0 ∨
    (S.filter (fun l => covers l s)).card = 2

def Adj {p q r : ℕ} (S : Finset (Line p q r)) (l m : Line p q r) : Prop :=
  l ∈ S ∧ m ∈ S ∧ ∃ s, covers l s ∧ covers m s

theorem adj_symm {p q r : ℕ} {S : Finset (Line p q r)} {l m : Line p q r}
    (h : Adj S l m) : Adj S m l := by
  obtain ⟨hl, hm, s, hs, ht⟩ := h
  exact ⟨hm, hl, s, ht, hs⟩

def Connected {p q r : ℕ} (S : Finset (Line p q r)) : Prop :=
  S.Nonempty ∧ ∀ l ∈ S, ∀ m ∈ S, Relation.ReflTransGen (Adj S) l m

noncomputable def mask {p q r : ℕ} (α : Fin p → Bool) (β : Fin q → Bool) (γ : Fin r → Bool) :
    Finset (Line p q r) := by
  classical
  exact Finset.univ.filter fun l => match l with
    | .pLine y z => β y ≠ γ z
    | .qLine x z => α x ≠ γ z
    | .rLine x y => α x ≠ β y

def weight {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f i = true)).card

theorem counts_p {p q r : ℕ} (S : Finset (Line p q r)) :
    counts S 0 = ((S.filter
      (fun l => match l with | .pLine _ _ => True | _ => False)).card : ℤ) := rfl

theorem counts_q {p q r : ℕ} (S : Finset (Line p q r)) :
    counts S 1 = ((S.filter
      (fun l => match l with | .qLine _ _ => True | _ => False)).card : ℤ) := rfl

theorem counts_r {p q r : ℕ} (S : Finset (Line p q r)) :
    counts S 2 = ((S.filter
      (fun l => match l with | .rLine _ _ => True | _ => False)).card : ℤ) := rfl

theorem weight_le {n : ℕ} (f : Fin n → Bool) : weight f ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

private theorem xor_card {m n : ℕ} (f : Fin m → Bool) (g : Fin n → Bool) :
    ((Finset.univ.filter fun xy : Fin m × Fin n => f xy.1 ≠ g xy.2).card : ℤ) =
      (weight f : ℤ) * (n - (weight g : ℤ)) + (m - (weight f : ℤ)) * weight g := by
  classical
  have hset : (Finset.univ.filter fun xy : Fin m × Fin n => f xy.1 ≠ g xy.2) =
      (Finset.univ ×ˢ Finset.univ).filter
        (fun xy : Fin m × Fin n => (f xy.1 = true) = (g xy.2 = false)) := by
    ext ⟨x, y⟩
    cases hf : f x <;> cases hg : g y <;> simp [hf, hg]
  rw [hset]
  have hcard := Finset.filter_product_card (Finset.univ : Finset (Fin m))
    (Finset.univ : Finset (Fin n)) (fun x => f x = true) (fun y => g y = false)
  rw [hcard]
  have hf := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ) (fun x : Fin m => f x = true)
  have hg := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ) (fun y : Fin n => g y = false)
  simp only [Finset.card_univ, Fintype.card_fin] at hf hg
  have hf' : ((Finset.univ.filter fun x : Fin m => f x = true).card : ℤ) +
      (Finset.univ.filter fun x : Fin m => ¬f x = true).card = m := by exact_mod_cast hf
  have hg' : ((Finset.univ.filter fun y : Fin n => g y = false).card : ℤ) +
      (Finset.univ.filter fun y : Fin n => ¬g y = false).card = n := by exact_mod_cast hg
  have hnot : (Finset.univ.filter fun y : Fin n => ¬g y = false) =
      Finset.univ.filter (fun y => g y = true) := by ext y; cases g y <;> simp
  rw [hnot] at hg' ⊢
  push_cast
  unfold weight
  nlinarith

theorem mask_counts {p q r : ℕ} (α : Fin p → Bool) (β : Fin q → Bool)
    (γ : Fin r → Bool) :
    counts (mask α β γ) = UniversalSynthesis.parity p q r (weight α) (weight β) (weight γ) := by
  classical
  let eP : (Fin q × Fin r) ↪ Line p q r :=
    ⟨fun yz => .pLine yz.1 yz.2, fun a b h => by cases a; cases b; simpa using h⟩
  let eQ : (Fin p × Fin r) ↪ Line p q r :=
    ⟨fun xz => .qLine xz.1 xz.2, fun a b h => by cases a; cases b; simpa using h⟩
  let eR : (Fin p × Fin q) ↪ Line p q r :=
    ⟨fun xy => .rLine xy.1 xy.2, fun a b h => by cases a; cases b; simpa using h⟩
  have hP : ((mask α β γ).filter
      (fun l => match l with | .pLine _ _ => True | _ => False)) =
      (Finset.univ.filter fun yz : Fin q × Fin r => β yz.1 ≠ γ yz.2).map eP := by
    ext l; cases l <;> simp [mask, eP]
  have hQ : ((mask α β γ).filter
      (fun l => match l with | .qLine _ _ => True | _ => False)) =
      (Finset.univ.filter fun xz : Fin p × Fin r => α xz.1 ≠ γ xz.2).map eQ := by
    ext l; cases l <;> simp [mask, eQ]
  have hR : ((mask α β γ).filter
      (fun l => match l with | .rLine _ _ => True | _ => False)) =
      (Finset.univ.filter fun xy : Fin p × Fin q => α xy.1 ≠ β xy.2).map eR := by
    ext l; cases l <;> simp [mask, eR]
  ext i
  fin_cases i
  · change (((mask α β γ).filter
      (fun l => match l with | .pLine _ _ => True | _ => False)).card : ℤ) = _
    exact ((congrArg (fun T : Finset _ => (T.card : ℤ)) hP).trans
      (by exact_mod_cast Finset.card_map _)).trans (xor_card β γ)
  · change (((mask α β γ).filter
      (fun l => match l with | .qLine _ _ => True | _ => False)).card : ℤ) = _
    exact ((congrArg (fun T : Finset _ => (T.card : ℤ)) hQ).trans
      (by exact_mod_cast Finset.card_map _)).trans (xor_card α γ)
  · change (((mask α β γ).filter
      (fun l => match l with | .rLine _ _ => True | _ => False)).card : ℤ) = _
    exact ((congrArg (fun T : Finset _ => (T.card : ℤ)) hR).trans
      (by exact_mod_cast Finset.card_map _)).trans (xor_card α β)

theorem count_p_pos {p q r : ℕ} (S : Finset (Line p q r)) :
    0 < counts S 0 ↔ ∃ y z, Line.pLine y z ∈ S := by
  classical
  change 0 < (((S.filter (fun l => match l with | .pLine _ _ => True | _ => False)).card : ℕ) : ℤ) ↔ _
  rw [Nat.cast_pos, Finset.card_pos]
  exact ⟨fun ⟨l, hl⟩ => by cases l <;> simp at hl; exact ⟨_, _, hl⟩,
    fun ⟨y, z, h⟩ => ⟨.pLine y z, by simp [h]⟩⟩

theorem count_q_pos {p q r : ℕ} (S : Finset (Line p q r)) :
    0 < counts S 1 ↔ ∃ x z, Line.qLine x z ∈ S := by
  classical
  change 0 < (((S.filter (fun l => match l with | .qLine _ _ => True | _ => False)).card : ℕ) : ℤ) ↔ _
  rw [Nat.cast_pos, Finset.card_pos]
  exact ⟨fun ⟨l, hl⟩ => by cases l <;> simp at hl; exact ⟨_, _, hl⟩,
    fun ⟨x, z, h⟩ => ⟨.qLine x z, by simp [h]⟩⟩

theorem count_r_pos {p q r : ℕ} (S : Finset (Line p q r)) :
    0 < counts S 2 ↔ ∃ x y, Line.rLine x y ∈ S := by
  classical
  change 0 < (((S.filter (fun l => match l with | .rLine _ _ => True | _ => False)).card : ℕ) : ℤ) ↔ _
  rw [Nat.cast_pos, Finset.card_pos]
  exact ⟨fun ⟨l, hl⟩ => by cases l <;> simp at hl; exact ⟨_, _, hl⟩,
    fun ⟨x, y, h⟩ => ⟨.rLine x y, by simp [h]⟩⟩

theorem site_filter {p q r : ℕ} (S : Finset (Line p q r)) (s : Site p q r) :
    S.filter (fun l => covers l s) =
      ({.pLine s.2.1 s.2.2, .qLine s.1 s.2.2, .rLine s.1 s.2.1} :
        Finset (Line p q r)).filter (fun l => l ∈ S) := by
  classical
  ext l
  cases l <;> simp [covers, and_comm, and_left_comm, eq_comm]

theorem Paired.parity {p q r : ℕ} {S : Finset (Line p q r)} (h : Paired S)
    (x : Fin p) (y : Fin q) (z : Fin r) :
    ((decide (.pLine y z ∈ S) != decide (.qLine x z ∈ S)) !=
      decide (.rLine x y ∈ S)) = false := by
  classical
  have hs := h (x, y, z)
  rw [site_filter] at hs
  by_cases hP : .pLine y z ∈ S <;> by_cases hQ : .qLine x z ∈ S <;>
    by_cases hR : .rLine x y ∈ S <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]

theorem Paired.mask_exists {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Line p q r)} (h : Paired S) :
    ∃ α β γ, S = mask α β γ := by
  classical
  obtain ⟨α, β, γ, hA, hB, hC⟩ := parity_factorization
    (⟨0, hp⟩ : Fin p) (⟨0, hq⟩ : Fin q) (⟨0, hr⟩ : Fin r)
    (fun y z => decide (.pLine y z ∈ S))
    (fun x z => decide (.qLine x z ∈ S))
    (fun x y => decide (.rLine x y ∈ S)) h.parity
  refine ⟨α, β, γ, ?_⟩
  ext l
  cases l with
  | pLine y z =>
    have hh := hA y z
    by_cases hl : .pLine y z ∈ S <;> cases hb : β y <;> cases hg : γ z <;> simp_all [mask]
  | qLine x z =>
    have hh := hB x z
    by_cases hl : .qLine x z ∈ S <;> cases ha : α x <;> cases hg : γ z <;> simp_all [mask]
  | rLine x y =>
    have hh := hC x y
    by_cases hl : .rLine x y ∈ S <;> cases ha : α x <;> cases hb : β y <;> simp_all [mask]

def rotateLine (p q r : ℕ) : Line p q r ≃ Line q r p where
  toFun
    | .pLine y z => .rLine y z
    | .qLine x z => .pLine z x
    | .rLine x y => .qLine y x
  invFun
    | .pLine z x => .qLine x z
    | .qLine y x => .rLine x y
    | .rLine y z => .pLine y z
  left_inv := by intro l; cases l <;> rfl
  right_inv := by intro l; cases l <;> rfl

def rotateSet {p q r : ℕ} (S : Finset (Line p q r)) : Finset (Line q r p) :=
  S.map (rotateLine p q r).toEmbedding

theorem rotate_paired {p q r : ℕ} {S : Finset (Line p q r)} (h : Paired S) :
    Paired (rotateSet S) := by
  classical
  intro s
  have heq : S.filter (fun l => covers (rotateLine p q r l) s) =
      S.filter (fun l => covers l (s.2.2, s.1, s.2.1)) := by
    ext l
    cases l <;> simp [rotateLine, covers, and_comm]
  simpa only [rotateSet, Finset.filter_map, Finset.card_map, Function.comp_def,
    Equiv.toEmbedding_apply, heq] using
    h (s.2.2, s.1, s.2.1)

theorem rotate_connected {p q r : ℕ} {S : Finset (Line p q r)} (h : Connected S) :
    Connected (rotateSet S) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨l, hl⟩ := h.1
    exact ⟨rotateLine p q r l, Finset.mem_map.mpr ⟨l, hl, rfl⟩⟩
  · intro l hl m hm
    obtain ⟨a, ha, hla⟩ := Finset.mem_map.mp hl
    obtain ⟨b, hb, hlb⟩ := Finset.mem_map.mp hm
    rw [← hla, ← hlb]
    apply (h.2 a ha b hb).lift (rotateLine p q r)
    intro u v hadj
    obtain ⟨hu, hv, s, hs, ht⟩ := hadj
    refine ⟨Finset.mem_map.mpr ⟨u, hu, rfl⟩, Finset.mem_map.mpr ⟨v, hv, rfl⟩,
      (s.2.1, s.2.2, s.1), ?_, ?_⟩
    · cases u <;> simpa [rotateLine, covers, and_comm] using hs
    · cases v <;> simpa [rotateLine, covers, and_comm] using ht

theorem rotate_counts {p q r : ℕ} (S : Finset (Line p q r)) :
    counts (rotateSet S) = ![counts S 1, counts S 2, counts S 0] := by
  classical
  ext i
  fin_cases i
  all_goals simp only [counts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons]
  all_goals change ((_ : Finset (Line q r p)).card : ℤ) = ((_ : Finset (Line p q r)).card : ℤ)
  all_goals congr 1
  all_goals rw [rotateSet, Finset.filter_map, Finset.card_map]
  all_goals congr 1; ext l; cases l <;> simp [rotateLine]

end CyclicAtoms.PrimeGrid
