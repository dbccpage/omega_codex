# prose bundle for atlas/archive/030_genesis/code/fixtures

Part 1. Unique sources: 1.

## `atlas/archive/030_genesis/code/fixtures/historical_claim_ledger.md`

- original: `atlas/archive/030_genesis/code/fixtures/historical_claim_ledger.md`
- sha256: `6d4beb7f0f2a00da850d837edb4c21e30deaf47422ddacff68966bc4220311c3`
- words: 1157

```markdown
# Paper 000 — Claim ledger

AuthorityEffect: None. First-publication review draft, 2026-10-09. Source results
below refer to `dbccpage/19L57G1` at
`f1d56c010e6ba10a3b9418bd7cc5953c067250f2`. Their source Lean statements were
inspected; no fresh build of that development is claimed. The manuscript supplies
pinned links for every named theorem. Current commands and remaining package work
are recorded in [the review status](docs/review_status_2026-10-09.md).

| ID | Type | Claim | Evidence and boundary |
| --- | --- | --- | --- |
| WDP-P000-001 | Definition | Absent input, empty word, literal `<>` and admitted ground differ. | §1; host representation is an explicit premise. |
| WDP-P000-002 | Source-reported observation | Three recorded Pre-Genesis runs illustrate semantic and state errors. | §2; pinned trial record/transcript references. No model identity, performance rate or theory-rediscovery claim. |
| WDP-P000-003 | Architectural requirement | Mention, supply, designation, admission, retention and operation require separate semantics. | §3; no estate-wide enforcement claim. |
| WDP-P000-004 | Written proposition | A task separating a collapsed pair cannot factor through the current quotient. | Proposition 000.1; same-report/different-answer contradiction. |
| WDP-P000-005 | Written theorem; source formal specialization | Answer recovery on the history report image exists exactly when the answer is constant on report fibers; the factor is unique on that image. | Theorem 000.2; first-match construction on a finite listed population. `Compression.factors_iff_fiberConstant` and `factor_unique_on_image` formalize the finite natural-number version. No automatic extension to an uninhabited answer type off-image. |
| WDP-P000-006 | Source model | Genesis has five regime fields, six event families, positive form arities, deduplicating token admissions, and well-formed contexts with at least one hole. | §6; `Basic.lean`, `model.py`, `observe.py`. Data indices, presentation labels and profiles are distinct. |
| WDP-P000-007 | Source formal result; written proof | The first pair-separation task has minimum item cost two in readings L and F over the entire declared response grammar. | §7; `cost1_insufficient_general`, `deltaU0_valid`, `deltaU0F_valid`. No form-arity bound in the theorem; changing the item grammar can change the cost. |
| WDP-P000-008 | Source formal result; bounded computation | Reading L has infinitely many nonisomorphic item-cost minima; both readings have one refined-cost minimum class at (2,1). | §7; `deltaK_valid`, `markK_pairwise_noniso`, `mu2_unique`, `mu2_unique_F`. Separate source enumeration at arity at most two: L six deltas/three classes, F ten/five. |
| WDP-P000-009 | Source formal result; written proof | With n fixed data, fresh well-formed targets, no new-datum response items and duplicate-free initial Q, m rounds satisfy 2(count(Q)+m) ≤ n(n−1). | §8; `closedRun_round_bound`, `closedRun_round_bound_from_empty`. The requirement count is the measure; this is not a runtime bound. |
| WDP-P000-010 | Written proposition; source formal result | An irreflexive witnessed edge has two distinct endpoints; its oriented two-point witness has a unique endpoint-preserving relation map to any chosen target witness. | Proposition 000.3 and §9; `irrefl_witness_ne`, `D2_initial_pointed`. The map is injective under irreflexivity; it need not describe every target edge or preserve nonedges. |
| WDP-P000-011 | Publication and implementation architecture | The trilogy has a reading sequence and a concrete Rust primitive-to-WDP construction connection. | §§10–11; `omega_wdp::genesis_construction` checks complete accepted-prefix states and interprets explicit incidence. No general source-code refinement or forced choice of interpretation is asserted. |
| WDP-P000-012 | Current verification scope | This is a review snapshot of an unfinished first-publication package. | §12; fresh source inventory and 146 passing scoped Rust tests, with commands/populations in the review status. No new model trial, full frozen-source gate run or source Lean build. |
| WDP-P000-013 | Source formal result | Token-aware replay commutes with state-dependent erasure; duplicate admissions erase to supply events. | §6; `Erasure.erase_step`, `erase_replay`. A theorem between Lean models, not a proof over Python or Rust source. |
| WDP-P000-014 | Source formal result | Membership-equivalent collection representations preserve the named execution and observation predicates. | §6; `RegimeExt`, `derivable_ext`, `collapsed_ext`, `separable_ext`, `validResponse_ext`. Equal datum counts and equal indexed form tables remain premises. |
| WDP-P000-015 | Written counting corollary | A regime with n data and form arities a_f has sum_f((n+1)^a_f−n^a_f) contexts. | §6; subtract hole-free slot tuples from all slot tuples. Directly matches `observe.contexts`; not attributed to a compiled source theorem. |
| WDP-P000-016 | Source formal result; written consequence | A fresh unary mark supplies a preserving response to every distinct admitted pair when existing requirements hold; maximal unguarded fixed-carrier closure reaches pair separation. | §8; `derivable_extend`, `mark_progress`, plus the finite round bound. Resource-limited search may stop earlier. |
| WDP-P000-017 | Direct source computation; counterexample | Adding an admitted uniform rule can erase a prior separation. | §8; two data, one unary instance on the first, then `AdmitRuleAll(0)`. Freshly reproduced; raw admission does not enforce requirement-preserving acceptance. |
| WDP-P000-018 | Source formal result | Cumulative regime element count never decreases; any changed regime cannot be reached again from its successor, and every cycle has constant regime. | §8; `SecondRun.Run.elems`, `ereplay_elems_lt_of_ne`, `no_return`, `cycle_regime_const`. Applies to all successful histories of the defined events, including switches; not a law of physical irreversibility or monotone profile refinement. |
| WDP-P000-019 | Source-reported computation and formal results | All twelve FORCED census rows were decided; 144 engines from two readings produced 288 bounded runs. | §8; `research/second/paper.md` §§7 and 11 and `second_run/receipts/forward.json`. Item/arity limits two, max_data four, fifteen rounds, 250-node guard. All-history element/irreversibility proofs remain distinct from bounded claims. |
| WDP-P000-020 | Source formal result; written proof | A finer equivalence induces a surjection to the coarser quotient, injective exactly when no former identification is lost. | §10; `collapseMap_surjective`, `collapseMap_injective_iff_reverse_refinement`, `collapseMap_compose`. Supplied equivalence relations; no inferred new primitive. |
| WDP-P000-021 | Source formal result; written proof | Compatible injective maps of two presentations into a common carrier exist exactly when their supplied translations satisfy both round trips. | §10; `faithful_descent_iff_round_trip_coherent`. Failure concerns those translations, not every possible replacement. |
| WDP-P000-022 | Conditional source formal result | Orbit representatives give complete isomorphism classification when selection lies in the orbit and is orbit-invariant; keys additionally require injective serialization. | §10; `CanonicalMinimizer.key_classification`, with regime relabelling results in `IsoCanon.lean`. Actual optimized normalization and search hypotheses require an implementation bridge. |
| WDP-P000-023 | Source historical record | The September 28 author-approved freeze closed both continuations while leaving the original seed completion gate unsatisfied. | §12; `docs/GENESIS_CLOSEOUT.md` §§9.4–10. Research phase, Alpha readiness and completion gate are separate axes; frozen pre-approval headers do not override approval. |
| WDP-P000-024 | Direct source computation; implementation defect | A source `NewDatum` can emit an existing token and fail to enlarge the regime. | §12; base data containing only `w1` generates `AdmitDatum("w1")`. Freshly reproduced from frozen `candidates.py`; corrected Rust behavior is separate companion work. |
| WDP-P000-025 | Fresh inventory | All 3,147 tracked source files and all 121 research directories have coverage dispositions. | [Source coverage](docs/source_coverage.md); metadata coverage does not certify all proof or algorithm contents. |

The earlier GEN-19L-01 through GEN-19L-05 ledger is preserved with the historical
report. Its statuses and counts are not promoted into this ledger without their
source-specific evidence and scope.

```
