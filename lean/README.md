# Lean formalization

Lean 4.19.0 with Mathlib v4.19.0, pinned by `lean-toolchain`, `lakefile.lean`, and `lake-manifest.json`.

## Usage

On a fresh clone, run `lake exe cache get` in `lean/` to fetch prebuilt Mathlib artifacts for the pinned `lake-manifest.json`, then `lake build` (or `lake_rebuild.bat` for a clean rebuild). See [PROOF_AUDIT.md](PROOF_AUDIT.md) for theorem statements and axiom checks.

## Definitions and elementary bounds

- [`CyclicAtoms/Defs.lean`](CyclicAtoms/Defs.lean): Definitions from [`INTRO.md`](../INTRO.md) (`Phase`, `Atom`, `Config`, `RotEquiv`, `IsChiral`, `BondAdj`, `BondReachable`, `IsConnected`, `IsMolecule`, `HasElement`, `multiplicity`, `size`, `InOutAssignment`, `IsBipartite`).
- [`CyclicAtoms/Elementary.lean`](CyclicAtoms/Elementary.lean): `2B = Σ p` (`two_mul_bonds_eq_sumDeg`, `even_sumDeg_of_paired`), isolation of identical atoms (`identical_atoms_isolated`, `identical_atoms_molecule_only_two`), walk helpers (`BondReachable.trans`, `BondReachable.symm`), and `parity_factorization`.
- [`CyclicAtoms/MaxSize.lean`](CyclicAtoms/MaxSize.lean): Three- and four-prime maximum size upper bounds and layered CRT constructions (`three_prime_upper_bound`, `three_prime_construction_twice`, `four_prime_upper_bound`, `four_prime_construction_twice`). Uniqueness of $K_{q,p}$ and the CRT reduction for four or more primes remain unformalized.

## Universal synthesis for any three distinct primes

`GeneralSynthesis.every_molecule_with_elements` in [`CyclicAtoms/GeneralSynthesis.lean`](CyclicAtoms/GeneralSynthesis.lean) proves that for any three distinct primes `{p, q, r}` in any order (including `2`), any `IsMolecule C` with elements in `{p, q, r}` can be formed from any binary feed pair (`M(p,q)/M(p,r)`, `M(p,q)/M(q,r)`, or `M(p,r)/M(q,r)`) via a `MolecularChain` of element-conserving `2→2` steps (allowing byproducts), producing `C` itself in the final stock. `GeneralSynthesis.valid_iff_original_molecule` proves that the parity catalog `Valid` characterizes `IsMolecule` formulas over `{p, q, r}`.

- **Synthesis and stock lifting:** [`UniversalSynthesis.lean`](CyclicAtoms/UniversalSynthesis.lean), [`MolecularSynthesis.lean`](CyclicAtoms/MolecularSynthesis.lean).
- **Circle geometry, classification, and witnesses:** [`PrimeGeometry.lean`](CyclicAtoms/PrimeGeometry.lean), [`PrimeGrid.lean`](CyclicAtoms/PrimeGrid.lean), [`PrimeGridClassification.lean`](CyclicAtoms/PrimeGridClassification.lean), [`OriginalClassification.lean`](CyclicAtoms/OriginalClassification.lean), [`PrimeGridRealization.lean`](CyclicAtoms/PrimeGridRealization.lean), [`PrimeMoleculeWitness.lean`](CyclicAtoms/PrimeMoleculeWitness.lean).

The general proof uses only `[propext, Classical.choice, Quot.sound]` (no `native_decide`, `sorry`, or custom axioms).

## `{3, 5, 7}` explicit-certificate specialization

While `GeneralSynthesis` proves existence abstractly via midpoint walks without `native_decide`, [`GeometricSynthesis.lean`](CyclicAtoms/GeometricSynthesis.lean) (`Geometry.every_molecule_with_elements357`) verifies the shorter explicit batch certificates (≤ 46 steps) and grid witnesses generated for `{3, 5, 7}` by `python -m chemistry.universal_synthesis` ([`Chemistry.lean`](CyclicAtoms/Chemistry.lean), [`Chemistry357.lean`](CyclicAtoms/Chemistry357.lean), [`Chemistry357Data.lean`](CyclicAtoms/Chemistry357Data.lean), [`Circle.lean`](CyclicAtoms/Circle.lean), [`GridLines.lean`](CyclicAtoms/GridLines.lean), [`GridAlignment.lean`](CyclicAtoms/GridAlignment.lean), [`Counting357.lean`](CyclicAtoms/Counting357.lean), [`GridWitness.lean`](CyclicAtoms/GridWitness.lean), [`GeometryWitness357.lean`](CyclicAtoms/GeometryWitness357.lean), [`GeometryWitnessData.lean`](CyclicAtoms/GeometryWitnessData.lean)).

See [`UNIVERSAL_SYNTHESIS.md`](../UNIVERSAL_SYNTHESIS.md) for the mathematical proof.
