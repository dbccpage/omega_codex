# Synthesis report: correction, diagnosis, and benchmark warrant

This report collects the maintained Institutional Darkening edition on `a32f21cbe0aaa85cac3c776878ae75093d5aef25`. That commit is the merge of the current-source audit ([PR 612](https://github.com/dbccpage/omega_codex/pull/612)). It contains the Darkening port and the manuscript reconciliation ([PR 607](https://github.com/dbccpage/omega_codex/pull/607), merge `c5e92c4a65353cbd01600c377571a9bb4f76bdf0`).

The report gives the correction and diagnosis interface, the benchmark theorem, the synthetic fixtures, and the empirical protocol each its own part. DER-10608 and DER-10609 keep the narrow results they already own. The fibre theorem stays in those owners. No new DAG node is added. No edition receipt is written.

The historical base cited by the manuscript is `25f6b6b2db89bb77b968e6746528e0d95a805cb0`. The maintained Rust port cited by the manuscript is `3c9ad3f89ad7ff2a06bd60dd8d305ea0fe9275a9`. Submitted copies stay in [submitted_sources.zip](receipts/promotion/submitted_sources.zip) and [rust_inputs.zip](receipts/promotion/rust_inputs.zip).

## 1. Source survey

| Source | Role on this edition |
|---|---|
| [Paper](paper.md) | Manuscript. Interface box, observation windows, and milestone dispositions. |
| [Claim ledger](paper_claim_ledger.md) | 57 identifiers. Each row names its declaration or its missing support. |
| [Change log](paper_change_log.md) | Prior identifiers reconciled to the current ledger. |
| [Program review](../institutional_program_review/REVIEW.md) | 2026-11-26 review. Sections 5 and 6 record the DAG decision and the completion criteria. |
| [Promotion register](docs/integration_candidates.md) | CAND-01, CAND-02, CAND-04, and CAND-05 dispositions, with the maintained commands. |
| [Companion studies](../README.md) | Cognitive-warfare manuscripts that share vocabulary and keep their own tasks. |

`omega_engine_applications/omega_codex_apps/codex_search/omega_memory.sqlite3` is absent on this tree, so this publication read no atlas packet. That absence is recorded. It is not a proof.

## 2. Mathematical propositions

The benchmark statement is IDA-C10, IDA-C11, and IDA-C12, owned by DER-10609. For every report `r` from the carrier to an optional carrier value, benchmark warrant implies external warrant exactly when every external pair with unequal external answers is a benchmark pair with unequal benchmark answers. The statement assumes decidable equality on the carrier and on both target types, and decidable benchmark membership. It places no finiteness condition on the carrier. IDA-C11 assumes every report in a supplied list already warrants the anchor. IDA-C12 assumes the predecessor warrants the anchor and that equality under the successor implies equality under the predecessor. [Declarations](../../../../lean4/CognitiveWarfare/BenchmarkWarrant.lean).

An uncovered external pair can be tied by a report that returns none on that pair and some value elsewhere. A restricted report family may omit that witness. Constructing an updater that meets the C11 and C12 premises remains open. DER-14900 is related by subject. The current proof modules contain no formal bridge to it.

Observer completion on a declared case list is DER-10608. A fixed panel decodes the target exactly when it separates every target-distinct pair tied by the initial report. Agreement on all queries allowed in a tree gives agreement of its output. The six global, per-fibre, and adaptive optima under path billing and union billing are a written argument plus the finite witnesses in [ObserverCompletion.lean](../../../../lean4/CognitiveWarfare/ObserverCompletion.lean). A general inequality for every optimizer is unresolved.

The three-case desk, `Band = {L, M, R}`, drops the count of two fixed nonconstant Boolean questions from 2 to 1 to 0. Three states are minimal for that drop: one state admits no nonconstant Boolean question, and two states give only the counts 2 and 0. The manuscript records the Lean names and the Rust census `find_210_chain_size`. [Paper, section 3](paper.md).

## 3. Maintained implementation

The carrier is the desk packet: band or lane, book, credit, port, and any carried evidence. The target is the named question's answer, or the external task a report is asked to warrant. A complete observation, in the executed fixtures, is the archive row, the root, the audit-sink note, the port, the public sort, and the priced read. A legal action is a read, probe, or write the policy permits. The decoder is the map from the retained presentation to an answer. Cost is the probe steps, read charges, or credit the claim counts. The time window is the named cut or the retry boundary.

Information is a retained distinction. Warrant is equal target answers inside one report fibre. Permission is a grant or other legal condition. A performed write is an executed book change.

The maintained Lean machine is [InstitutionalCorrectionModel.lean](lean4/InstitutionalCorrectionModel.lean). The maintained Rust module is [institutional_dark_age.rs](../../../../code/rust/cognitive_warfare/institutional_dark_age.rs) in the `inquiry-boundary` crate. [Maintained differences](receipts/promotion/maintained_differences.md) records the four overlay hashes and each intentional difference.

On an absent ticket both implementations return `NotReviewed`. A delivered agreement still returns `Agrees`. The 288-case grid, with the ticket delivered, reaches six dispositions whose counts sum to 288: Append 28, WriteDenied 28, BudgetExhausted 64, MissingArchiveRow 32, Mixed 8, Agrees 128. D01 rejects a duplicate probe id. D04 keeps prerequisite-gated probes out of the static panel checkers. D05 returns typed errors for requests the exhaustive solver will not run. Matching Lean and Rust traces on these executed fixtures are finite conformance.

The two observation windows stay in force. Capable and erased M agree before the final review. Erased M and R agree through the recorded final outcome, including the budget-exhausted disposition, the read count, and the book `[false]`. A leaked attempt-1 note, or a root that distinguishes M from R, breaks the applicable equality on those fixtures.

## 4. Synthetic experiments

On 27 single-turn fixtures the checklist, the source-checking competitor, and the warrant-audited evaluator made 21, 3, and 0 wrong decisions. On eight synthetic three-turn trajectories the counts were 5, 2, and 0. Comparison class: those named fixtures, scorers, and per-case budgets. The counts are scheduled results on that class. [Single-turn record](receipts/promotion/single_turn.json). [Three-turn record](receipts/promotion/multi_turn.json).

Changed-target and self-score examples remain the finite witnesses `rsi_unanchored_self_score_improves_while_adequacy_degrades` and `rsi_self_trace_indistinguishable_from_adequate_update` in [ObserverCompletionModel.lean](lean4/ObserverCompletionModel.lean). [Scoring notes](../244_prescribed_self_scores_and_external_recovery/cand-05_scoring_examples.md).

## 5. Empirical protocol

M6 is the zero-data AST-07 preregistration. The checked configuration sets a cohort cap of 100 and a minimum of two annotators. No articles were collected. No annotations were produced. A collection edition is a separate publication, and collection was not authorized for this report. [Protocol](../246_a_checked_media_protocol_with_zero_articles/ast07_media_protocol_preregistration.md). [Configuration record](receipts/promotion/ast07.json).

The historical claim that record volume causes institutional decline remains not established (`IDA-H01`). Finite coexistence of rising record count, intact archival data, and lost effective correction is the witnessed statement (`IDA-O08`).

## 6. Milestones

Each row states the result that holds, the terms it uses, the source and check, the obstruction to the next stronger inference, and the disposition.

### M1. Lean–Rust transition refinement

One Rust review step and the following handoff were executed on the maintained fixtures, including an absent ticket, a malformed packet, a stale row, exhausted credit, and a denied write. Both implementations return `NotReviewed` on an absent ticket, and a delivered agreement still returns `Agrees`.

Terms: the executed fixture list. The relation that would cover tickets, packets, roots, observations, dispositions, books, and read charges for every input in a declared domain was not defined.

Source and check: [paper, section 11](paper.md), [promotion register](docs/integration_candidates.md), and the `inquiry-boundary` tests named below. This publication did not re-run those tests.

Obstruction: the missing relation. Cross-language trace agreement on the executed fixtures is finite conformance.

Disposition: unresolved as a refinement theorem. Finite conformance stands for the executed fixtures.

### M2. Observation and optimizer

The accessible arguments in the executed fixtures are the archive row, the root, the audit-sink note, the port, the public sort, and the priced read. Capable and erased M agree before the final review. Erased M and R agree through the recorded final outcome. A leaked note or a distinguishing root breaks the applicable equality on those fixtures.

Terms: those fixtures, and the two bills already named for the observer panel. The six global, per-fibre, and adaptive optima remain a written argument plus the finite witnesses in `CognitiveWarfare.ObserverCompletion`.

Source and check: [paper, sections 7 and 9](paper.md) and [ObserverCompletion.lean](../../../../lean4/CognitiveWarfare/ObserverCompletion.lean).

Obstruction: a general inequality for every optimizer, and an all-policy lower bound, both require the observation interface and the cost of every admissible validation query. The leaked-note and distinguishing-root fixtures obstruct an equality that ignores those arguments.

Disposition: the windowed equalities and the finite witnesses stand. The general optimizer inequality is unresolved.

### M3. Warrant-preserving updater

No warrant-preserving updater was constructed. The synthetic scores stay on the two fixture records in section 4. An independent comparator for provenance-disjoint held-out cases was not frozen.

Terms: IDA-C10 ranges over all optional reports. IDA-C11 and IDA-C12 assume anchor warrant and the stated refinement. The synthetic counts are scheduled results on the named fixtures.

Source and check: [BenchmarkWarrant.lean](../../../../lean4/CognitiveWarfare/BenchmarkWarrant.lean) and the two JSON records.

Obstruction: an updater that meets the C11 and C12 premises is absent. A self-generated passing score is the witness that an internal grade can move while external warrant does not.

Disposition: conditional transfer stands. The updater and the frozen comparator are unresolved.

### M6. Institutional correction and the public-media pilot

For a workflow the manuscript names the desk roles, the packet, the grant, and the cut-to-cut window. The executed traces include an authorized append, a write denial, a missing archive row, and `NotReviewed`. AST-07 remains the zero-data preregistration in section 5.

Terms: the finite desk fixtures, and the preregistered configuration with zero articles.

Source and check: [paper, sections 9 and 10](paper.md) and [ast07.json](receipts/promotion/ast07.json).

Obstruction: prevalence, a longitudinal claim, and a causal claim need a collection edition and a sampling design. Collection was not authorized.

Disposition: protocol and finite desk traces stand. Empirical media standing is unclaimed.

### M7. Authentication and lifecycle

Accepted token fields agree with the pinned row. The arithmetic tag uses the token's supplied cut. The verifier has no independently expected cut.

Terms: field consistency of an accepted token against the pinned row (`IDA-S01`).

Source and check: [paper, section 5.2](paper.md) and the promotion register.

Obstruction: freshness, root rotation, key custody, concurrent writers, deletion and reindexing, duplicate delivery, and crash recovery are unspecified. No adversary and no protocol were selected.

Disposition: unimplemented as a security claim. The arithmetic-tag result stays accepted-field consistency.

## 7. Reproducible commands

From the repository root, with the pinned Lean 4.33.0 toolchain and cached Rust dependencies. These are the commands the promotion register exposes for the maintained edition. This publication did not re-execute `lake` or `cargo`. The recorded outcomes live in the promotion receipts and in the manuscript sentences cited above.

```powershell
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test institutional_dark_age --test papers_009_011
cargo run --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --example promotion_evidence -- single
cargo run --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --example promotion_evidence -- multi
cargo run --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --example promotion_evidence -- protocol
```

The twenty submitted wrapper tests remain the historical baseline: 19 included tests and one smoke test. They are evidence for the submitted overlay. The commands above are the maintained port's own checks.

On `a32f21cbe` this publication ran `py -3.12 -B experiments/institutional_program_review/verify_claim_links.py`. It exited 0 and reported 57 Darkening identifiers, 110 knowledge-transfer identifiers, and 717 local links. Published validation, the formal driver, and every Lean or Cargo command were left on their earlier receipts.
