import CyclicAtoms.OriginalClassification
import CyclicAtoms.PrimeMoleculeWitness
import CyclicAtoms.MolecularSynthesis

namespace CyclicAtoms.GeneralSynthesis

open UniversalSynthesis PrimeGeometry

/-- `Valid` holds iff there exists an `IsMolecule` configuration over `{p, q, r}` with formula `f`. -/
theorem valid_iff_original_molecule (t : Parameters) (f : Formula) :
    Valid t.p t.q t.r f ↔
      ∃ C : Config, IsMolecule C ∧ Elements t.p t.q t.r C ∧
        configFormula t.p t.q t.r C = f := by
  constructor
  · intro hf
    exact t.every_valid_realizable hf
  · rintro ⟨C, hm, he, hformula⟩
    rw [← hformula]
    exact t.original_molecule_valid C hm he

/-- Every `IsMolecule` over three distinct primes `{p, q, r}` can be produced
from any two binary feed species via element-conserving `2→2` steps, yielding `C` itself. -/
theorem every_molecule_with_elements (p q r : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (C : Config) (hm : IsMolecule C)
    (helements : ∀ e : ℕ, C.HasElement e → e = p ∨ e = q ∨ e = r)
    (pair : Fin 3) :
    ∃ initial final : Multiset (Molecule p q r),
      (∀ m ∈ initial, m.formula ∈ feedPair p q r pair) ∧
      MolecularChain p q r initial final ∧ ∃ m ∈ final, m.config = C := by
  let t : Parameters := ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩
  have hC : Elements p q r C := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact helements _ ⟨i, rfl⟩
  have hrealize : ∀ f : Formula, Valid p q r f → ∃ m : Molecule p q r, m.formula = f := by
    intro f hf
    obtain ⟨D, hD, heD, hformula⟩ := t.every_valid_realizable hf
    exact ⟨⟨D, hD, heD⟩, hformula⟩
  obtain ⟨initial, final, hi, hc, ht⟩ :=
    synthesis_of_classification_and_realization p q r hp.two_le hq.two_le hr.two_le
      hpq hpr hqr (fun m => t.original_molecule_valid m.config m.molecule m.elements)
      hrealize ⟨C, hm, hC⟩ pair
  exact ⟨initial, final, hi, hc, ⟨⟨C, hm, hC⟩, ht, rfl⟩⟩

/-- info: 'CyclicAtoms.GeneralSynthesis.valid_iff_original_molecule' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valid_iff_original_molecule

/-- info: 'CyclicAtoms.GeneralSynthesis.every_molecule_with_elements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms every_molecule_with_elements

end CyclicAtoms.GeneralSynthesis
