FAMILY: quantum
# Stage 6 Problem 1 (DER-14600): Inner-separability and TwoMoves R4 countermodels retiring OWE-10304, OWE-15, and OWE-14 as NEEDED

Freeze this text as `claim_v1` for Stage 6 Problem 1 (`DER-14600` on `R4`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 6 tests whether three open terms on `B-PHYS` and `R4` — `inner_separability_terms` (`OWE-10304`), `capacity_conservation_terms` (`OWE-15`), and `reciprocity_terms` (`OWE-14`) — are forced by upstream observation-counting (`DER-13001`), outer two-sector mixing (`DER-12301`), or the base `TwoMoves.Comparison` structure (`DER-80..85`), or whether explicit integer countermodels show each term is genuinely needed:

1. **Coupled positive-definite integer readout (`OWE-10304` vs `DER-13001`):**
   - On `P := Int x Int`, define `qCoupled (m, n) : Int := m * m - m * n + 2 * n * n` and two-sector readout `rCoupled (a, b) := qCoupled a + qCoupled b`.
   - Compare duplicate-idempotent origin counting `witnessCount` (`DER-13001`, where `witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs)`) against `MixLaw _ 2 1` and slot-disjoint additivity `SlotDisjointAdd q : forall x y, ((x.1 = 0 \/ y.1 = 0) /\ (x.2 = 0 \/ y.2 = 0)) -> q (padd x y) = q x + q y`.
2. **Pairwise L1 `TwoMoves.Comparison` countermodel (`OWE-15` and `OWE-14`):**
   - On `Carrier := Int x Int` with componentwise `zero`, `add`, `neg`, `smul`, define `cost (a, b) := (a.natAbs : Int) + (b.natAbs : Int)` and squared cost `N u := cost u * cost u`.

## Claim QM1

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Strict positive definiteness, inner/outer mixing, and coprime unit calibration of `qCoupled` without `Split`:** Establish `four_mul_qCoupled_sq_sum : 4 * qCoupled (m, n) = (2 * m - n) * (2 * m - n) + 7 * (n * n)`, `qCoupled_nonneg`, `qCoupled_eq_zero_iff : qCoupled z = 0 <-> z = (0, 0)`, `qCoupled_inner_mix : MixLaw qCoupled 2 1`, `rCoupled_outer_disjoint_add`, `rCoupled_outer_swap`, `rCoupled_outer_mix : Keeps rCoupled rCoupled 2 1`, `qCoupled_unit_atom : qCoupled (1, 0) = 1`, `qCoupled_coprimeCount : CoprimeCount qCoupled`, `not_split_qCoupled : ¬ Split qCoupled` (`qCoupled (1, 1) = 2 != 3`), and `qCoupled_not_isotropic_square : ¬ exists w : Int, forall z, qCoupled z = w * UnitCalibration.E z`.
2. **Observation-identity bridge (`DER-13001` vs `OWE-10304`):** Show `witnessCount` is duplicate-idempotent (`witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs)`) so any count-once readout invariant under duplicating a witness fails `MixLaw _ 2 1` on every nonzero state, whereas `SlotDisjointAdd q <-> (q (0, 0) = 0 /\ Split q)`.
3. **Refutation of `CapacityConservation` (`OWE-15`) and `Reciprocity` (`OWE-14`) on `TwoMoves.Comparison`:** Construct `l1PairComparison : TwoMoves.Comparison` verifying all 18 structure fields on `Int x Int` with `cost (a, b) = |a| + |b|`, and establish `not_l1Pair_capacityConservation : ¬ l1PairComparison.CapacityConservation` (at `u = (1, 0), v = (0, 1)`, `N(u + v) + N(u - v) = 8 != 4 = 2 * (N u + N v)`) and `not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity` (`u = (1, 0)` is probe-independent of `v = (1, -1)` for all `p, q` with `0 < q` since `(|q + p| + |-p|)^2 >= q^2`, while at `p = -1, q = 1`, `N(1 * v + (-1) * u) = N(0, -1) = 1 < 4 = 1^2 * N(v)`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), run the exact `729`-form census over `A, D, C in {-4..4}` (`9^3 = 729` binary quadratic forms `A m^2 + D m n + C n^2`), counting forms that are PSD, strictly positive definite, `MLaw`-keeping (`C = A - D`), `CoprimeCount`, and `Split` (`D = 0`), confirming non-split coupled witnesses such as `(1, -1, 2)` survive every condition except `Split`, alongside a bounded grid check of `l1PairComparison` probe-independence asymmetry and capacity-conservation failure.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
