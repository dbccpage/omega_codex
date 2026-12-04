---
id: "DER-219"
code: "CW-DECODER-MINIMAX-HALF-MAX-FIBRE-WIDTH"
title: "Decoder Minimax on a Finite History Set: Half the Maximal Fibre Width, Attained by the Midpoint Decoder"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.DecoderMinimax"
lean_file: "fm/lean/Math/WitnessedDifference/DecoderMinimax.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_decoder_minimax_verification.json"
parents:
  - "OWE-01"
  - "DER-153"
  - "TFQ-0660"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_decoder_minimax_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-219: Decoder Minimax on a Finite History Set: Half the Maximal Fibre Width, Attained by the Midpoint Decoder

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction (no evaluator that reads only the report can beat half the widest fibre on the listed states) with its attainment (the midpoint decoder). It is not an operational specification and not a performed witnessing, and it makes no claim about any real decoder, observer or system.

**The model.** A finite history set is a list of states `hs : List X`. A report is `p : X → A` with decidable equality on `A`. The target is `f : X → Int`. For each report value, the fibre bounds are computed from the list:

    lo(a) = least f x over listed x with p x = a,     hi(a) = greatest such f x,
    maxWidth = largest hi(a) − lo(a) over the fibres met by hs   (0 on the empty list).

An evaluator `ev : X → Int` is report-only on `hs` (`ReportOnlyOn p hs ev`) when listed states with equal reports get equal values. Values are read at an integer scale `k`: the value `z` stands for `z/k`. The worst scaled error is `worst k f ev hs = max_{x ∈ hs} |k·f x − ev x|`.

**The minimum.**

- Task: predict `f x` for every listed state `x`, reading only the report `p x`.
- Comparison class: every evaluator that is report-only on `hs`, at every integer scale `k`. Every decoder `D : A → Int` composed with `p` is in the class. At `k > 0` this covers every rational-valued decoder at a common denominator, since the listed states are finitely many.
- Cost measure: the worst absolute error over the listed states, in units `1/k`.
- Lower bound: `k · maxWidth ≤ 2 · worst k` for every member of the class. In target units: error at least `maxWidth/2`. The content is at `k > 0`; for `k ≤ 0` the inequality holds trivially and says nothing.
- Attainment: the midpoint decoder `lo + hi`, read at scale 2, has `worst 2 = maxWidth`, that is, error exactly `maxWidth/2`.
- Threshold form: on a non-empty history set, a scale-2 decoder with doubled error at most `b` on every listed state exists iff `maxWidth ≤ b`.

`maxWidth` is also the largest same-report gap `|f x − f y|` over listed states, attained by a listed pair when `hs` is non-empty.

## §2. Derivation

Step 1 (computed bounds). `lo_le_hi_bounds`: for `x ∈ hs`, `lo p f hs (p x) ≤ f x ∧ f x ≤ hi p f hs (p x)`. `bounds_attained`: there are listed `y0, y1` in the fibre of `p x` with `f y0 = lo …` and `f y1 = hi …`. The list extrema are `lowOf`, `highOf` with `lowOf_le`, `le_highOf`, `lowOf_mem`, `highOf_mem`.

Step 2 (width as a gap). `pair_le_maxWidth`: for listed `x, y` with `p x = p y`, `qabs (f x - f y) ≤ maxWidth p f hs`. `maxWidth_witness` (`hs ≠ []`): some listed `x, y` with `p x = p y` and `f y - f x = maxWidth p f hs`. `maxWidth_nil`: the empty list has width 0.

Step 3 (scaled pair floor). `scaled_pair_floor`: for `ev x = ev y`,

    k * qabs (f x - f y) ≤ 2 * max (qabs (k * f x - ev x)) (qabs (k * f y - ev y)).

It is obtained by applying `ComponentReports.fiber_diameter_le` (TFQ-0660) to `absMetric` at `k * f x`, `k * f y`. `pair_floor_of_scaled` recovers the scale-2 pair floor of DER-153.

Step 4 (lower bound). `scaled_floor`: `ReportOnlyOn p hs ev → k * maxWidth p f hs ≤ 2 * worst k f ev hs`. `decoder_floor`: the same for `fun x => D (p x)`. `reportOnlyOn_of_reportOnly`: a `ReportOnly` evaluator of DER-153 is in the class.

Step 5 (attainment). `mid_error_le`: for listed `x`, `qabs (2 * f x - mid p f hs (p x)) ≤ fibreWidth p f hs (p x)`. `midpoint_worst`: `worst 2 f (fun x => mid p f hs (p x)) hs = maxWidth p f hs`.

Step 6 (the minimum). `decoder_minimax`:

    worst 2 f (fun x => mid p f hs (p x)) hs = maxWidth p f hs
      ∧ ∀ (k : Int) (ev : X → Int), ReportOnlyOn p hs ev → k * maxWidth p f hs ≤ 2 * worst k f ev hs.

`minimax_threshold_iff` (`hs ≠ []`): `(∃ D : A → Int, ∀ x ∈ hs, qabs (2 * f x - D (p x)) ≤ b) ↔ maxWidth p f hs ≤ b`.

Step 7 (decided fixtures). `legacy_same_fixture`: two states with the same report and targets 112, 143: width 31, midpoint value 255, midpoint worst doubled error 31 (radius 31/2 and midpoint 255/2 at scale 2). `legacy_distinct_fixture`: with different reports the width and the worst error are 0. `off_midpoint_worse`: the constant decoder 224 has worst 62.

Step 8 (negative fixtures). `reportOnly_needed`: the evaluator `2 * legF x`, which reads the state, has worst 0 against width 31 and is not report-only. `history_set_needed`: the midpoint computed from the one-element list `[0]` has doubled error 62 at the unlisted state 1 of the same fibre. `threshold_needs_nonempty`: on the empty list the bound `−1` is met while `¬ maxWidth ≤ −1`.

## §3. Lean Correspondence

Module `WitnessedDifference.DecoderMinimax` in `fm/lean/Math/WitnessedDifference/DecoderMinimax.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_decoder_minimax_verification.json`: the receipt records 37 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 19; none: 9; propext: 9. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 37 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `lo_le_hi_bounds`
- `bounds_attained`
- `pair_le_maxWidth`
- `maxWidth_witness`
- `scaled_pair_floor`
- `pair_floor_of_scaled`
- `scaled_floor`
- `decoder_floor`
- `reportOnlyOn_of_reportOnly`
- `mid_error_le`
- `midpoint_worst`
- `decoder_minimax`
- `minimax_threshold_iff`
- `legacy_same_fixture`
- `legacy_distinct_fixture`
- `off_midpoint_worse`
- `reportOnly_needed`
- `history_set_needed`
- `threshold_needs_nonempty`
- `maxWidth_nil`

Supporting statements bound to the node: `le_listMax`, `listMax_nonneg`, `listMax_le`, `listMax_cases`, `lowOf_le`, `le_highOf`, `lowOf_mem`, `highOf_mem`, `decoder_reportOnlyOn`, `error_le_worst`, `worst_le`, `worst_nonneg`, `mem_fibVals`, `of_mem_fibVals`, `le_qabs`, `neg_le_qabs`, `mul_qabs_le`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-153` (derives): imports FiberMinimaxAcceptor and uses ReportOnly (reportOnlyOn_of_reportOnly); replaces its supplied fibre bounds and attaining pair by bounds computed from a finite history set and states the minimum over all report-only decoders; its scale-2 pair_floor is recovered from the scaled pair floor (pair_floor_of_scaled).
- from `TFQ-0660` (derives): imports ComponentReports directly and applies fiber_diameter_le to absMetric at k f x, k f y (scaled_pair_floor); uses qabs.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction from the statements. Source: the CW repository at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, `papers/001_contextual_prediction_and_self_certification/lean4/EmbeddedQuantitative.lean` (`midpoint_error`, `fiber_pair_lower_bound`, `midpoint_decoder_attains`, `attained_fiber_minimax`, where the radius, the fibre bounds and an attaining pair are supplied), `code/finite_limits.py` (`fiber_certificate`, `verify_fibers`) and `code/tests/test_finite_limits.py` (`test_scalar_minimax_and_explicit_decoder`) of the same paper. The module imports `WitnessedDifference.ComponentReports` and `WitnessedDifference.FiberMinimaxAcceptor` (DER-153).

Differences from the source, as recorded: `Int` targets and `Int` decoder values at scale `k` in place of `Real`; the radius, bounds and attaining pair are computed from the finite history set, not supplied; the empty history set gives width 0 where the Python certificate refuses; the list extrema `lowOf`, `highOf` carry in substance the `foldObs` lemmas of DER-153 and are kept separate because `addObs` needs a seed pair; the certificate checker and its refusals are not carried.

Named modelling inputs (not Lean axioms): chosen carriers (`Int` targets and values, finite list history set); `DecidableEq` on the report type; report-only read as agreement on equal reports of listed states; `Int` scaling of rational data.

## §6. Limits and What Is Not Claimed

- The minimum is over the listed states only. `history_set_needed` shows the midpoint of the listed states can be far off at an unlisted state of the same fibre.
- The cost measure is worst-case absolute error. Average error is not treated.
- Rational data only, through integer scaling. No real-valued claim is made.
- The class is deterministic report-only evaluators. Randomized decoders are not treated.
- OPEN/OWED, as recorded: randomized decoders, average-error cost, infinite history sets, real-valued targets.
- Not claimed: any statement about entropy, mutual information or rates. This is a worst-case width bound, not a coding theorem.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
