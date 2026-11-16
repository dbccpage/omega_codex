# Booked-phase programme: overall verdict after 22 rounds (2026-11-16)

Directory: `booked_phase_round0` (outside omega_codex; no PR, no commit). Lean 4.33.0, core only.
Every theorem listed is checked with axioms ⊆ {propext, Quot.sound}: no Classical.choice, sorry or
native_decide. That holds through to `projEquiv_correct`, and Fable reran the axiom check
independently. Per-target reports:
* ROUND0_REPORT.md
* ROUND1_REPORT.md
* ROUND2_REPORT.md
* ROUNDS3-7_REPORT.md
* TARGET_B_REPORT.md
* TARGET_C_REPORT.md
* this file

## The verified chain
| Layer | Main theorem | File |
|---|---|---|
| Exact AQ evaluation, step bound | `eval_correct`, `steps_le` | AQEval.lean |
| Booking kernel (coordinate / affine) | `booked_exact`, `bookedEvalCQ_correct` | AQEval, AffineBook |
| Clifford and Clifford+CCZ compilers | `clifford_amplitude`, `ccz_amplitude` (k = #CCZ) | Clifford, CCZCompiler |
| Support-aware reduction | `reduce_correct` | SupportAware |
| Lower bounds / certified minimum | `aq_third_difference`, `local_aq_bound`, `twoCCZ_min` | LowerBound, MinTwoCCZ |
| Invariance under affine change | `booking_invariant` | Invariance |
| Equivalence of presentations | `equivAQ_correct`, `equivCirc_correct` | Equiv, CircEquiv |
| Map equivalence up to scalar | `choiInner_correct`, `cs_equality`, `projEquiv_correct` | Choi, ProjEquiv |

## Is it right?
**Yes, as mathematics.** Five rounds of independent referees (Astra via the OpenAI API, and Fable as
a separate Claude subagent that never saw Astra's output) found no unsound theorem. They did find
scope overstatements, and I fixed or documented each one. In Round 22 Fable cross-checked
`projEquiv` against brute-force matrices on 16,807 circuit pairs and found 0 mismatches.

**No, as new mathematics.** Every target collapsed onto known results:
* booking size = linear rank / strength of the cubic part;
* lower bounds = third-difference / slice-rank criteria;
* equivalence = standard stabilizer / Choi / Hilbert–Schmidt tests.

What is new is the artifact: an axiom-minimal, core-Lean, end-to-end verified chain, including the
Cauchy–Schwarz equality case over Z[i].

**For a reasoning machine that sorts presentations of maps**, this is a sound but narrow base.
* It decides, with proof, whether two H/S/CX presentations denote the same map up to a scalar.
* It certifies the cost of a presentation in a stated class, and certifies when nothing in that class
  does better.

## Open items, from the Round 22 referees
1. **The normalised-unitary semantics bridge.** Prove `run C = 2^{h/2} U_C` against an independent
   unitary semantics over Q(√2, i). That turns "proportional over Q(i)" into "equal up to global
   phase", and it also discharges the always-true "C1 nonzero" clause (both referees).
2. **Joining booking to equivalence.** Equivalence is Clifford-only, so the priced non-Clifford
   layer (booking and lower bounds) is not yet connected to it. Next theorem (Fable):
   `projEquivCCZ_correct` for Clifford+CCZ circuits, with `aqCalls ≤ 2^(cczCount C1 + cczCount C2)`.
3. **End-to-end cost.** `steps` counts term visits of `eval` only. Compile, presentation sizes, form
   widths and integer growth are uncounted.
4. **Projective equality is not yet proved to be a congruence** under composition.

## Recommendation
Stop iterating here and choose deliberately. Item 2 is the natural next block: it makes the
non-Clifford "price" part of the sorting relation. Item 1 is the most important correctness bridge.
Neither is expected to yield new mathematics. Both strengthen the verified tool.
