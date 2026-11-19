FAMILY: relativity
# Stage 7 Problem 3 (DER-14702): Scalar vs two-component walk step-graph cohomology retiring OWE-10601 as NEEDED

Freeze this text as `claim_v1` for Stage 7 Problem 3 (`DER-14702` on `B-PHYS`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 7 links `DER-12602` (`ScalarWalkNoMixing`) with Stage 5 integer graph cohomology (`DER-14500`, `GraphTallyCohomology`) to price `declared_scalar_walk_terms` (`OWE-10601` on `B-PHYS`):

1. **Deterministic 1-branch step graph of a norm-preserving scalar walk:**
   - By `ScalarWalkNoMixing.no_mixing`, any 1-component translation-invariant nearest-neighbour walk on `Z/p` (`p >= 5`) preserving point-mass norm has at most one nonzero tap (`a`, `b`, or `c`), so each active site at step `t` transitions to at most one site `(x + delta) mod p` at step `t + 1`.
   - For `p >= 1` and horizon `T : Nat`, define `detShiftGraph p hp T shift : Graph ((T + 1) * p) (T * p)` with `(T + 1) * p` time-indexed sites and `T * p` step links.
2. **Two-component coined/spinor walk with quadratic norm keeping and diamond loops:**
   - Define two-component Gaussian-rational states `TwoCompState := Int -> G x G` (or cleared-denominator integer/Gaussian pairs) with Hadamard-shift update `spinorStep` combining coin mixing `(u + d, u - d)` and opposite spatial shifts `(x - 1, x + 1)` (at scale `1/2` in `Q` / `GaussianRat`, or scale-2 quadratic weight law).
   - Compare its active 2-step diamond transition graph (`n = 4` sites, `m = 4` links, `c = 1` component, cycle rank `k = 1`) against `detShiftGraph`.

## Claim REL3

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Zero cycle rank and exactness of every tally on `detShiftGraph`:** Construct explicit `SpanningForestData (detShiftGraph p hp T d) p 0` (`c = p` isolated spatial chains, `k = 0` chords, `(T + 1) * p + 0 = T * p + p`), and establish `detShiftGraph_all_h1_zero` showing that for EVERY link tally `w : Cochain1 (T * p)`, `classOf (detShiftGraph p hp T d) w = zeroClass _` (so `H1Class` is trivial and no closed interference loop exists on the 1-component norm-preserving support graph for `p >= 5` via `ScalarWalkNoMixing.no_mixing`).
2. **Unitary/norm-preserving two-component coined walk on `Z/p`:** Construct `spinorWalk` on `Int -> G x G` (periodic mod `p`) using rational-Pythagorean or Hadamard-half coin (`(3/5, 4/5)` or `(1/2)` two-step / Hadamard coin over `GaussianRat`), establishing `spinorWalk_periodic`, `spinorWalk_preserves_point_norm` (total two-component norm on `Z/p` is preserved on point-mass states and general periodic states), and `spinorWalk_nontrivial_mixing` (starting from a single localized component at `x = 0`, one or two steps populate multiple distinct sites with nonzero amplitude, refuting the 1-component `no_mixing` conclusion once internal spinor components are permitted).
3. **Nonzero `H1Class` diamond interference loop for the two-component walk (`OWE-10601` -> `NEEDED DER-14702`):** Construct the 2-step active transition graph `spinorDiamondGraph : Graph 4 4` (`(0, 0) -> (1, -1), (1, +1) -> (2, 0)`), build `SpanningForestData spinorDiamondGraph 1 1` of cycle rank `k = 1`, and exhibit a link phase/tally cochain with `classOf spinorDiamondGraph w != zeroClass spinorDiamondGraph`, pricing the 1-component `declared_scalar_walk_terms` architecture as `NEEDED DER-14702`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), compare step-graph invariants `(n, m, c, b1 = m + c - n)` across `p in {5, 7, 11}` and horizons `T in {1, 2, 3, 4}` for single-branch scalar shifts (`b1 = 0` everywhere) versus two-branch spinor/coined walks (computing exact active reachable vertex/link counts from `x = 0` with `b1 = (T - 1)^2` for `2 T < p`: `b1 = 0, 1, 4, 9` at `T = 1, 2, 3, 4`), and verify exact integer-scaled norm conservation across `T = 0..=4` steps on `Z/11`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
