---
id: "DER-153"
code: "CW-LGGR-FIBER-MINIMAX-GREATEST-SOUND-ACCEPTOR-K-PAIR-FLOOR"
title: "Greatest Sound Report-Only Acceptor, Verdict Ceiling and k-Pair Error Floor"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.FiberMinimaxAcceptor"
lean_file: "fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_fiber_minimax_acceptor_verification.json"
parents:
  - "OWE-01"
  - "TFQ-0660"
  - "TFQ-0626"
  - "DER-118"
children:
  - "DER-208"
  - "DER-219"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_fiber_minimax_acceptor_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-153: Greatest Sound Report-Only Acceptor, Verdict Ceiling and k-Pair Error Floor

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction (what any evaluator that reads only the report must get wrong), together with one formal distinction (the greatest sound report-only acceptance set). It is not an operational specification and not a performed witnessing, and it makes no claim about any real evaluator, institution or system.

**The model.** States are `x : X`; a report is `p : X → A`. The fibre of a report value `y` is `{x | p x = y}`. An evaluator `ev` on states is report-only (`ReportOnly p ev`) when it agrees on states with equal reports. A colliding pair for a classification `q` is a pair `x, y` with `p x = p y` and `q x ≠ q y`.

**What is derived.**

1. Whole-fibre acceptance. Accept a report value `y` iff every `x` with `p x = y` is correct. This acceptance set is sound, and an acceptance set on reports is sound iff it is contained in it. So it is the greatest sound one. In a decided fixture a pointwise correct state is rejected by every sound acceptor.
2. Verdict ceiling. A report-only evaluator is wrong at one point of every colliding pair. The same holds for an evaluator of the form `E' ∘ f ∘ p`.
3. **k-pair floor.** Task: classify states by `q`. Comparison class: report-only evaluators. Two cost measures, stated separately.
   - Number of listed colliding pairs on which the evaluator errs at one of the two points: it equals the full list length `k`, with no disjointness hypothesis.
   - Number of distinct misclassified states among the listed ones: at least `k` when the pairs are pairwise disjoint. A decided countermodel with two pairs sharing a state shows this count fails without disjointness.
4. **Pair floor on a doubled integer scale.** Task: predict an `Int` target `f x` from the report `p x`. Comparison class: report-only evaluators `ev : X → Int`, valued at scale 2 (a value `z` stands for `z/2`). Cost measure: the larger of the two doubled absolute errors `|2 f x − ev x|` at two states of one fibre. Lower bound: `|f x − f y|`. With supplied fibre bounds `lo ≤ f ≤ hi` and a supplied pair attaining them, the midpoint decoder `lo + hi` has doubled error at most `hi − lo` on the fibre, and every report-only evaluator has doubled error at least `hi − lo` at one of the two states. No minimum over all decoders is computed here.
5. Refinement and recursion. A supplied factoring map from a finer report to a coarser one lets every coarse decoder's error profile be realised on the finer report; the converse can fail. An iteration of a report-reading update obeys the same ceiling and floor.
6. Online facts. Adding an observation does not decrease the spread of the running bounds; a trace collision persists in every extension of the trace.

## §2. Derivation

Step 1 (whole-fibre acceptance). `wholeFiber_sound`: `Sound p Corr (WholeFiber p Corr)`. `sound_iff_le_wholeFiber`: `Sound p Corr S ↔ ∀ y, S y → WholeFiber p Corr y`. `pointwise_correct_strictly_larger`: with the constant report on `Bool` and correctness "`b = true`", the state `true` is correct, and every sound `S` rejects its report.

Step 2 (verdict ceiling). `verdict_ceiling`: `ReportOnly p ev`, `p x = p y` and `q x ≠ q y` give `ev x ≠ q x ∨ ev y ≠ q y`. `verdict_ceiling_postprocessed`: the same for `E' (f (p ·))`. `collision_of_not_fiber_constant` links failure of fibre constancy to `Collision` of `ComponentReports` (TFQ-0660), given a `Decidable (Collision p q)` instance.

Step 3 (k pairs). `hitCount_eq_length`: for a report-only `ev` and a list `ps` with `AllColliding p q ps`, `hitCount q ev ps = ps.length`. `distinct_error_states` (extra hypothesis `ps.Pairwise Disj`): there is a duplicate-free list `ws` of erroneous states with `ws.length = ps.length`, each drawn from a listed pair. `shared_state_countermodel`: two colliding pairs that are not disjoint, hit count 2, and every duplicate-free list of erroneous states has length at most 1.

Step 4 (pair floor). `pair_floor`: for `f ev : Y → Int` and `ev x = ev y`,

    qabs (f x - f y) ≤ max (qabs (2 * f x - ev x)) (qabs (2 * f y - ev y)).

It is obtained by applying `ComponentReports.fiber_diameter_le` to `absMetric`; it is not re-derived. `attained_fiber_minimax`: given `hb : ∀ x, lo (p x) ≤ f x ∧ f x ≤ hi (p x)` and states `x0, y0` in the fibre `a` with `f x0 = lo a`, `f y0 = hi a`: (i) `qabs (2 * f x - (lo a + hi a)) ≤ hi a - lo a` on the fibre; (ii) equality at `x0`; (iii) for every report-only `ev`, `hi a - lo a ≤ max (qabs (2 * f x0 - ev x0)) (qabs (2 * f y0 - ev y0))`.

Step 5 (refinement, recursion). `refinement_decoder_transfer`: if `r x = h (r' x)` then for every `D : A → Int` there is `D' : A' → Int` with the same doubled error at every `x`. `refinement_strictly_helps`: a decided instance where the finer report has error 0 and every decoder on the coarser one has doubled error at least 2. `recursion_verdict_ceiling` and `recursion_pair_floor`: the ceiling and the floor for `out (iterFrom upd p s0 xs)` on two histories `xs`, `ys` with `ReportAgree p xs ys`.

Step 6 (online). `addObs_spread_mono`: `spread b ≤ spread (addObs b t)`. `trace_collision_mono`: if every element of `T` is in `T'` then `TraceCollision p q T → TraceCollision p q T'`.

## §3. Lean Correspondence

Module `WitnessedDifference.FiberMinimaxAcceptor` in `fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_fiber_minimax_acceptor_verification.json`: the receipt records 35 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 17; none: 18. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 35 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `wholeFiber_sound`
- `sound_iff_le_wholeFiber`
- `pointwise_correct_strictly_larger`
- `verdict_ceiling`
- `verdict_ceiling_postprocessed`
- `hitCount_eq_length`
- `distinct_error_states`
- `shared_state_countermodel`
- `pair_floor`
- `attained_fiber_minimax`
- `refinement_decoder_transfer`
- `refinement_strictly_helps`
- `recursion_verdict_ceiling`
- `recursion_pair_floor`
- `addObs_spread_mono`
- `trace_collision_mono`
- `collision_of_not_fiber_constant`

Supporting statements bound to the node: `sound_le_wholeFiber`, `verdict_ceiling_comp`, `no_exact_evaluator_of_collision`, `exact_evaluator_fiber_constant`, `hitCount_postprocessed`, `cm_error_iff`, `midpoint_error`, `midpoint_error_fiber`, `midpoint_floor_fixture`, `iterFrom_congr`, `addObs_widens`, `addObs_contains`, `foldObs_spread_mono`, `foldObs_contains`, `foldObs_lo_attained`, `foldObs_hi_attained`, `streaming_verdict_ceiling`, `trace_collision_not_downward`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `TFQ-0660` (derives): imports ComponentReports and applies fiber_diameter_le to absMetric (pair_floor), and uses Collision and not_fiber_constant_iff_collision
- from `TFQ-0626` (extends_to): sits beside the report-only error floor; adds the k-pair count with its disjointness countermodel and the greatest sound acceptor
- from `DER-118` (extends_to): whole-fiber acceptance is the all-along acceptance of the image-descent module on another carrier; cited, not imported
- to `DER-208` (extends_to; DERIVED): the two-point fiber minimax and its online monotonicity from the same legacy files are on main in FiberMinimaxAcceptor and are not restated here.
- to `DER-219` (derives; DERIVED): imports FiberMinimaxAcceptor and uses ReportOnly (reportOnlyOn_of_reportOnly); replaces its supplied fibre bounds and attaining pair by bounds computed from a finite history set and states the minimum over all report-only decoders; its scale-2 pair_floor is recovered from the scaled pair floor (pair_floor_of_scaled).

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction from the statements. Sources: the CW repository at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, `papers/001_contextual_prediction_and_self_certification/lean4/{MindContracts,EmbeddedQuantitative}.lean` and `papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/Observer.lean`; LGGR at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, `lean4/{LggrVII,LggrVIII}.lean`. Consulted source, at the same CW revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`: `papers/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`, declaration `fiber_soundness_is_maximal`. It is listed under that CW revision in the module header of `fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean`; the DAG statement does not list it. The CW files use Mathlib, `Real` and classical logic. The module imports `WitnessedDifference.ComponentReports`.

Differences from the sources, as recorded: `Int` at scale 2 in place of `Real`; the unused disjointness hypothesis of the source's two-pair theorem is dropped from the hit count; `k` pairs in place of two; deterministic recursion only; the source's comparison of minimax values under refinement is carried as a transfer of decoder error profiles with no infimum; `attained_fiber_minimax` is per fibre with a supplied attaining pair.

Named modelling inputs (not Lean axioms): `DecidableEq` on the verdict type; the `Decidable (Collision p q)` instance; "report-only" defined as agreement on equal reports; the correctness predicate, the fibre bounds, the attaining pair and the factoring map are supplied; `Int` scaling of rational data; finite lists.

## §6. Limits and What Is Not Claimed

- `attained_fiber_minimax` takes the fibre bounds and an attaining pair as inputs. The minimum over all report-only decoders with bounds computed from a finite history set is not here; DER-219 carries it.
- The scale-2 `Int` form covers rational data only. No real-valued claim is made.
- The floors are over report-only evaluators and deterministic report-reading recursions. No claim is made over a wider class.
- OPEN/OWED, as recorded: randomized decoders and randomized recursion; the infimum over all decoders on a finite history set (in this module); the Python fixture with radius 31/2.
- Not claimed: any reading about real evaluators, certification bodies or minds.

## §7. Discrepancies between the DAG Text and the Lean

One provenance point, not a contradiction in the mathematics. The DAG statement lists the CW files of papers 001 and 003 and the two LGGR files; the Lean module header lists one more consulted source, CW `papers/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean` at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d` (§5). Every theorem name in the DAG statement is declared in the Lean file and the statements read for this paper agree with the DAG wording.
