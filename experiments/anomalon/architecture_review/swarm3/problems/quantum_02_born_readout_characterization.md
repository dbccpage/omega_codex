FAMILY: quantum
# Stage 6 Problem 2 (DER-14601): Born readout characterization via dephasing descent, inner-separable mixing, and coprime unit calibration, retiring OWE-10306 as NEEDED

Freeze this text as `claim_v1` for Stage 6 Problem 2 (`DER-14601` on `B-PHYS`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Across `DER-12400` (`BornObserver.DiagonalRetraction`), `DER-12304` (`InnerSeparability`), and `DER-12305` (`UnitCalibration`), diagonal retraction on `Mat n := Fin n -> Fin n -> GaussInt`, inner-separable two-sector mixing on `P := Int x Int`, and coprime unit calibration were established separately. Stage 6 assembles them into a bidirectional characterization of the integer Born readout on pure states `psi : Fin n -> GaussInt` with rank-1 outer density `pureDensity psi j k := GaussInt.mul (psi j) (GaussInt.conj (psi k))`, together with explicit independence countermodels for each hypothesis:

1. **Dephasing descent on `Mat n` (`DER-12400` + `DER-13002`):**
   - `dephase : Mat n -> (Fin n -> GaussInt)` and `cexp rho := incl (dephase rho)` satisfy `dephase (incl p) = p`.
   - A matrix readout `F : Mat n -> Int` descends through `dephase` (`exists g, forall rho, F rho = g (dephase rho)`) iff `F` is `cexp`-invariant (`forall rho, F (cexp rho) = F rho`).
2. **Additive per-slot readout induced by `q : P -> Int`:**
   - On `psi : Fin n -> GaussInt`, a per-slot map `q : P -> Int` induces the `n`-slot total `slotReadout n q psi := fsum n (fun j => q (psi j).re, (psi j).im)`.

## Claim QM2

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Pure-state diagonal retraction and `cexp` descent:** Establish `dephase_pureDensity : forall (psi : Fin n -> GaussInt) (j : Fin n), dephase (pureDensity psi) j = <GaussInt.norm (psi j), 0>`, Hermiticity and `PosRe` of `pureDensity psi` and `cexp (pureDensity psi)`, and `matrixReadout_descends_dephase_iff_cexp_invariant : (exists g, forall rho : Mat n, F rho = g (dephase rho)) <-> (forall rho : Mat n, F (cexp rho) = F rho)`.
2. **Born readout characterization (`born_readout_characterization_iff`):** For any `q : P -> Int`, show that `(q (0, 0) = 0 /\ (forall z, 0 <= q z) /\ Split q /\ MixLaw q 2 1 /\ CoprimeCount q)` holds **if and only if** `forall z : P, q z = UnitCalibration.E z`, and consequently for every `n : Nat` and `psi : Fin n -> GaussInt`, the induced `n`-slot readout equals the Born diagonal trace `fsum n (fun j => (dephase (pureDensity psi) j).re) = fsum n (fun j => GaussInt.norm (psi j))`.
3. **Three-pillar non-redundancy countermodels (retiring `OWE-10306` as `NEEDED DER-14601`):** Exhibit in the same module:
   - *(No dephasing descent)* off-diagonal-sensitive `quadRe rho allOnes` at `n = 2`, which fails `cexp`-invariance and therefore fails `dephase` descent;
   - *(No `Split`, `OWE-10304`)* `qCoupled` (`m^2 - m n + 2 n^2`), which satisfies `q (0, 0) = 0`, `0 <= q z`, `MixLaw q 2 1`, and `CoprimeCount q`, yet fails `Split` and differs from `E` at `(0, 1)`;
   - *(No `CoprimeCount`, `OWE-10306`)* `qw 2` (`2 * E`), which descends through `dephase` (`2 * (dephase (pureDensity psi) j).re`) and satisfies `q (0, 0) = 0`, `0 <= q z`, `Split`, and `MixLaw _ 2 1`, yet fails `CoprimeCount` (`qw 2 (1, 0) = 2 != 1`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), verify `dephase` fibre-constancy vs off-diagonal sensitivity on `2 x 2` and `3 x 3` `GaussInt` pure-state matrices, filter the `729`-form quadratic grid `A, D, C in {-4..4}` down through `PosSemidef -> MixLaw -> Split -> CoprimeCount` to confirm `E(m, n) = m^2 + n^2` (`A = 1, D = 0, C = 1`) is the unique survivor, and verify the three drop-one countermodels.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
