# DER-13004 · Holonomy does not force a point of view

Milestone 10.3, continuing [DER-13002 and DER-13003](der_13002_report_descent.md).
Open remainder: OWE-11004 (any phenomenal reading). This is a recorded negative.

## The refused inference

"The arrangement returned and the relative tally did not, so the unmatched count lives on
an inner side no report can carry: to know it, be him." **Not a theorem.** It fails at the
step from "this report omits a distinction" to "every report must omit it".

| Piece | Where |
|---|---|
| Lean, 12 theorems, imports `Reasoning.WalkHolonomy` | `fm/lean/Math/Reasoning/ReportClosure.lean` |
| Rust kernel (closure check, refinement, shape refusals) | `code/rust/math/information_theory/information/report_closure.rs` |
| Rust tests (fixtures, unequal-table refusals, 160,434 cases, sharpness to n = 7) | `code/rust/checks/checks_g03/tests/test_report_closure.rs` |

## What replaces it

- `closure_iff`: a readout is recoverable from jointly used reports iff no two records that
  every report identifies differ in it. `residue_iff`: failure is exactly such a pair, a
  residue **relative to the declared family**, not one that survives every enlargement.
- Refinement: starting from report `q`, each added report splits a block, so at most
  `n − |q(X)|` are needed (checked exhaustively in Rust). `indicator_sharp` records that
  dropping any one indicator leaves a residue; the Rust check shows all `n − 1` can be
  needed. `combined_reports`: two insufficient reports, jointly enough.
- `copy_protocol`: the arrangement returns, the relative count changes by 1 (tallies 2
  and 1), and each self-tally is a function of itself. `faithful_report`. The Rust replay
  also checks closure through the copy sent across.
- `relative_offset`: difference-only comparisons fix tallies up to one constant per reached
  component. `counter_lift`: a full state that carries its counter has zero closed tallies;
  the loop lives in the coarse report, not in the full state.
- `tagged_catalogue`: the neutral catalogue is the sigma type of participant-tagged
  passages; indexing by participant succeeds where erasing the index fails.
- `ambiguity_flag_descends`: "this report is ambiguous" is itself a function of the report.
- `fresh_predicate_free`: terms silent about a fresh predicate admit its empty and full
  expansion; they settle nothing about it.

## Verdict and what stays owed

Source: an external write-up, "finite mind" (2026-11-18), verdict C, re-derived. Passage
bookkeeping removes the need for an extra container where the unmatched count happened. It
leaves phenomenal experience untouched and does not derive the dynamics producing the count.
Any reading of a tally, flag or predicate as experience is OWE-11004.
