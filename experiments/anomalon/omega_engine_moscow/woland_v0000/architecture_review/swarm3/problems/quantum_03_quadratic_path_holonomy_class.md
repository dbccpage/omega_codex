FAMILY: quantum
# Stage 6 Problem 3 (DER-14602): Quadratic path-sum transport and Stage 5 degree-1 H1Class holonomy on time-sliced step graphs

Freeze this text as `claim_v1` for Stage 6 Problem 3 (`DER-14602` on `B-PHYS`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

`DER-347` (`WitnessedDifference.QuadraticPathSum`) evaluates sums of turn-periodic phases `iph C z turnLen S` over 2-step quadratic actions `a * ((x1 - x0)^2 + (x2 - x1)^2)`, while Stage 5 `DER-14500` (`WitnessedDifference.GraphTallyCohomology`) classifies additive walk tallies on finite directed graphs `G : Graph n m` by their degree-1 cohomology class `classOf G G.w : H1Class G` with spanning-forest chord rank `k = m + c - n`. Stage 6 bridges multiplicative path-phase interference directly to `H1Class G` (without staking any generic sign-problem claim or any value of `hbar`):

1. **Multiplicative walk-phase transport:**
   - Given `C : PhaseCarrier A`, `z : A`, `turnLen : Nat`, and `G : Graph V E`, define `walkPhase C z turnLen G gamma := iph C z turnLen (Walk.tally gamma)` for any `gamma : Walk G u v`.
2. **Time-sliced 2-step quadratic diamond graph (`quadDiamondGraph a`):**
   - `4` places `(t = 0, x = 0)`, `(t = 1, x = 0)`, `(t = 1, x = 1)`, `(t = 2, x = 0)` and `4` directed links (`0 -> 1` weight `0`, `1 -> 3` weight `0`, `0 -> 2` weight `a`, `2 -> 3` weight `a`), with connected count `c = 1` and cycle rank `k = 4 + 1 - 4 = 1`.

## Claim QM3

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Walk-phase concatenation, exactness path-independence, and loop-holonomy ratio:** When `0 < turnLen` and `C.pow z turnLen = C.one`, establish `walkPhase_append : walkPhase C z turnLen G (Walk.append gamma1 gamma2) = C.mul (walkPhase C z turnLen G gamma1) (walkPhase C z turnLen G gamma2)`, `walkPhase_exact_indep` (when `classOf G G.w = zeroClass G`, `walkPhase C z turnLen G gamma1 = walkPhase C z turnLen G gamma2` for all `gamma1, gamma2 : Walk G u v`), and `relative_phase_eq_loop_tally` relating `walkPhase` along `gamma1` vs `gamma2` via the closed-loop tally `Walk.tally (Walk.append gamma1 (Walk.reverse gamma2))` (`C.mul (walkPhase C z turnLen G gamma2) (iph C z turnLen (Walk.tally (Walk.append gamma1 (Walk.reverse gamma2)))) = walkPhase C z turnLen G gamma1`).
2. **Cohomology class `[2 * a]` on `quadDiamondGraph a`:** Construct explicit `SpanningForestData (quadDiamondGraph a) 1 1` (`n = 4, m = 4, c = 1, k = 1`), show its chord-basis `H1Class` coordinate equals `2 * a`, establish `quadDiamond_h1_nonzero : a != 0 -> classOf (quadDiamondGraph a) (quadDiamondGraph a).w != zeroClass (quadDiamondGraph a)`, and establish `quadDiamond_exact_iff_a_zero : classOf (quadDiamondGraph a) (quadDiamondGraph a).w = zeroClass (quadDiamondGraph a) <-> a = 0`.
3. **Time-sliced middle-sum bridge to `QuadraticPathSum`:** Build the general `m`-slice 2-step graph `quadMiddleGraph m a x0 x2` (`n = m + 2` places, `2 * m` links) where branch `x < m` carries link weights `a * (x - x0)^2` and `a * (x2 - x)^2`, and show that summing `walkPhase C.toPhaseCarrier z m` over the `m` two-step branches reproduces `QuadraticPathSum.quadratic_middle_sum_general` whenever `a * ((v + v - 1) + (v + v - 1)) = m * t`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), build `quadDiamondGraph(a)` and `quadMiddleGraph(m, a, x0, x2)` for `m in {2, 3, 4, 5}`, compute Stage 5 `H^1` chord-cycle basis vectors (`b0 = 1, b1 = m - 1`), verify exactness iff `a == 0`, and check cyclotomic/Gaussian integer path sums against `quadratic_middle_sum` for odd `m = 3, 5`, `m = 2`, and the `m = 4` Gaussian `z = i` non-shiftable witness.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
