# Institutional Darkening: Records, Correction, and the Limits of Diagnosis

The first promotion covers observer completion and conditional transfer of warrant. A result has force on the terms stated for it. The [claim ledger](paper_claim_ledger.md) gives the declaration or evidence for each claim, and the [change log](paper_change_log.md) reconciles prior identifiers.

**Evidence editions.** The submitted copies stay frozen in [submitted_sources.zip](receipts/promotion/submitted_sources.zip) and [rust_inputs.zip](receipts/promotion/rust_inputs.zip). The working-tree [institutional machine](lean4/InstitutionalCorrectionModel.lean) is that submitted Lean text on this checkout. The maintained Rust edition is the `inquiry-boundary` crate. Its institutional module is [institutional_dark_age.rs](../../../../code/rust/cognitive_warfare/institutional_dark_age.rs). It keeps `strong_control` and `evaluate_warrant`, and it carries the overlay witnesses that begin at `string_set`. [ObserverCompletionModel.lean](lean4/ObserverCompletionModel.lean) stays the checked-in fixture; the submitted copy re-embeds panel theorems already declared in `CognitiveWarfare.ObserverCompletion`. These sentences depend on the replay tools and this port in the same tree. The historical base commit is `25f6b6b2db89bb77b968e6746528e0d95a805cb0`. The maintained Rust port is `3c9ad3f89ad7ff2a06bd60dd8d305ea0fe9275a9`. [Maintained differences](receipts/promotion/maintained_differences.md) records the four overlay hashes and each intentional difference. Matching Lean and Rust traces on the executed fixtures are finite conformance. A refinement relation is not claimed. The [ledger](paper_claim_ledger.md) names the declaration, check, revision, and remaining limitation for each affected row.

**Interface.** The carrier is the desk packet: band or lane, book, credit, port, and any carried evidence. The target is the named question's answer, or the external task a report is asked to warrant. A complete observation is the argument list the claim gives that reader: archive row, root, note, routing, metadata, clock, and priced validation query. A legal action is a read, probe, or write the policy permits. The decoder is the map from the retained presentation to an answer. Cost is the probe steps, read charges, or credit the claim counts. The time window is the named cut or the retry boundary. Information is a retained distinction. Warrant is equal target answers inside one report fibre. Permission is a grant or other legal condition. A performed write is an executed book change.

## 1. Central Thesis and Evolution of the Question

The core thesis surviving audit and formalization is:

> **An institution can preserve and multiply records while losing the means to turn a witnessed discrepancy into an authorized correction. Its public reports may also be insufficient to reveal that loss.**

Earlier informal notes asked whether rising information production causes declining intelligence under a working label of an "institutional dark age." Later drafts inverted that error by treating the absence of a historical dataset as a refutation of the mathematical possibility itself. Separating the logical possibility from empirical prevalence clarifies what survives:

1. Finite coexistence of rising record count, intact archival data, and lost effective correction is constructively witnessed in this model (`IDA-O08`).

2. Historical prevalence and any causal connection between record volume and institutional decline remain **not established** (`IDA-H01`).

## 2. Six Distinct Institutional Questions

Early drafts collapsed publication, internal memory, inquiry cost, authorization, execution, and external audit into a single scalar score. The model keeps six questions distinct (`T-08, T-09`):

| Question | What Must Be Established | Representative Failure Mode |
|---|---|---|
| **What was published?** | Content accessible to the specified reader interface | Duplicate batch lines leave equality kernels unchanged (`IDA-K02`) |
| **What remains recoverable?** | Whether the required answer factors through the retained presentation | Desk sorting or sealing merges distinct target fibers (`IDA-K03`) |
| **What can still be discovered?** | Permitted probes, availability mode (`Strict` vs `SignedOff`), prerequisites, bundle bans, and budget | `Credit = 0`, barred ports, `Off` under `Strict`, or banned pairs (`IDA-P01–P07`) |
| **What can be revised?** | Recognition of a discrepancy against a root-consistent record and authority to append | Missing `writer_grant`, missing ticket, or inconsistent packet (`IDA-O01`, `IDA-D02, IDA-D03`) |
| **What was actually corrected?** | An executed transition trace and updated ledger receipt | Unchallenged wrong incumbent `[0]` or `WriteDenied` sink (`IDA-O01–O03`) |
| **What can an auditor determine?** | Whether the auditor's accessible observations separate the candidate configurations | Public sort stream, fixed-grant `credit = 0`, `StaleKeep`, or identical 3-cut transcript (`IDA-C01–C04`, `IDA-O08`) |

A record can remain intact while its key correspondence is broken, its lookup port is denied, its query credit is exhausted, or the reviewer lacks write authority. Those are distinct failures that can leave the same final book `[0]` unchanged while requiring different remedies.

---

## 3. Finite Mathematics: Factorization and Three-Case Minimality

On a declared list of cases, an answer on the occupied report image is decodable exactly when equal reports give equal answers. The panel theorem supplies a fallback answer for a total decoder beyond this image (`IDA-K01`, `IDA-P01`).
$$\forall x, y \in K,\quad r(x) = r(y) \implies q(x) = q(y).$$
Duplicating a report into copies $(r, \dots, r)$ leaves its equality kernel unchanged and cannot resolve a split fiber (`IDA-K02`).

### 3.1 Three-Case Coarsening ($2 \to 1 \to 0$) and Minimality (`IDA-K03`)

Let the finite carrier be $Band = \{L, M, R\}$ with two fixed nonconstant Boolean questions:
$$q_A(b) = [b = L] = (1, 0, 0), \qquad q_B(b) = [b = M] = (0, 1, 0).$$
Across three desk cuts (`workAtCut`):

| Cut | Retained Presentation | Equivalence Classes | Recoverable Questions | Count |
|---|---|---|---|---:|
| **Cut 1 (Intake)** | `intakeBand b` ($b \in \{L, M, R\}$) | $\{L\} \mid \{M\} \mid \{R\}$ | $q_A$ and $q_B$ | $2$ |
| **Cut 2 (Sort)** | `sortLane (sortOfBand b)` ($L \mapsto \text{fast},\; M,R \mapsto \text{regular}$) | $\{L\} \mid \{M, R\}$ | $q_A$ only ($q_B$ splits $M, R$) | $1$ |
| **Cut 3 (Sealed)** | `sealed` | $\{L, M, R\}$ | Neither ($q_A$ splits $L, M$; $q_B$ splits $M, R$) | $0$ |

Deterministic coarsening factors Cut $1 \to$ Cut $2 \to$ Cut $3$ (`desk_coarsening_factors_cut1_to_cut2`, `desk_coarsening_factors_cut2_to_cut3`), dropping the count of recoverable fixed questions $2 \to 1 \to 0$ (`cut1_recovers_both`, `cut2_recovers_A_splits_B`, `cut3_splits_both`).

**Minimality (`find_210_chain_size`):** Three states are strictly minimal for a deterministic $2 \to 1 \to 0$ drop on two distinct nonconstant Boolean questions. On $|K| = 1$, no nonconstant Boolean question exists. On $|K| = 2$, every nonconstant Boolean question has the same equality kernel (the discrete partition into singletons), so any presentation recovers either both questions ($2$) or neither ($0$); recovering count $1$ cannot occur. Exhaustive partition enumeration in Rust confirms `find_210_chain_size(1) == None`, `find_210_chain_size(2) == None`, and `find_210_chain_size(3).is_some()`.

### 3.2 Lane, tab and post-processing

Lane and tab together determine `qB` on {L,M,R}. On that full carrier, sealed plus tab ties L and M although their answers differ. On the declared {M,R} subcarrier, tab alone determines `qB`. Deterministic post-processing preserves every existing split and can introduce new ones. These are `IDA-K04` and `IDA-K02`.

Earlier source notes had mathematical defects that are retired explicitly:
- **Grok R2 high-bit to parity:** $high(0) = high(1) = 0$ while $parity(0) = 0 \neq parity(1) = 1$, so parity does not factor through high-bit (`factors_checked` returns `Ok(false)`).
- **Grok R3 $q_A \wedge q_B$ mistake:** $q_A(b) \wedge q_B(b) = 0$ identically on $\{L, M, R\}$. The repaired unticked default (`cover_tick = 0` on $q_B$) is falsified on $h^* = M$ (`witness_band_M_falsifies_unticked_B`).
- **Grok Q4 unrestricted split rate:** Injective $r = [0, 1, 2]$ has split rate $0$ on every nonempty subcarrier $K \subseteq H$.

## 4. Operational Issuance, Dispositions, and the `NotReviewed` Repair

The finite review fixtures use the following desk fields.
- **Registrar** observes only `(key, q, cover_tick)` and issues `rev = 0` (`bit = cover_tick`).
- **Intake / Sort / Closing Clerks** pass reduced `WorkPayload` (`Intake(Band)` $\to$ `Sort(Lane)` $\to$ `Sealed`), `book`, and `credit` across cuts without browsing earlier intake payloads.

The Lean procedure also receives an archive row carrying the band and a raw root equal to 22 on M and 33 on R. A policy with access to these arguments can distinguish the cases. An all-policy lower bound would need a complete observation interface and terms for the availability and cost of validation queries.

On the 288-case combinatorial grid (`3 bands × 2 questions × 3 cuts × 2 credits × 2 ports × 2 grants × 2 archive-presence flags`, all with `ticket_delivered = true`), `execute_review` reaches **6** mutually exclusive dispositions (`test_ast01_288_grid_and_case1_to_case6`):
`Append` (`28`), `WriteDenied` (`28`), `BudgetExhausted` (`64`), `MissingArchiveRow` (`32`), `Mixed` (`8`), and `Agrees` (`128`), summing to `288`.

The wider Rust `ReviewDisposition` enum holds **10** variants after repairing **`IDA-D03`**:
`NotReviewed`, `Agrees`, `Append`, `WriteDenied`, `BudgetExhausted`, `MissingArchiveRow`, `BrokenCorrespondence`, `AccessDenied`, `Mixed`, `Conflict`.
Previously, when `ticket_delivered == false`, both Rust (`execute_review_with_root`) and Lean (`runReview`) returned `Agrees` even when the incumbent `[0]` contradicted the true state (`h* = M, q_B`). The maintained Rust and Lean sources return `NotReviewed` for that input. A delivered review that agrees still returns `Agrees` (`test_ida_d03_d04_d05_not_reviewed_panel_prereq_and_typed_errors` in the maintained crate). The frozen ZIP is the submitted copy of the same repair. The review-revision file returned `.agrees` for the undelivered ticket.

In the maintained Lean machine, at the single mistaken incumbent `[0]` on $(h^* = M, q_B, \text{Cut } 2)$, `hStar_M_cut2_separation_of_statuses` separates `append`, `writeDenied`, `budget`, `missing`, `notReviewed`, `mixed` (Cut 3 `tabPort`), and Cut 3 `bandPort` `append`.

## 5. Carried-Evidence Retry, Note Isolation, and Trust Boundary Repair

The carried-evidence retry connects memory, transport, query credit, and write authority across a Cut $2 \to$ Cut $3$ handoff (`IDA-O02, IDA-O07`):

1. **Attempt 1 (Cut 2, $h^* \in \{M, R\}$, $q_B$, incumbent `[0]`, `credit = 1`, `grant = false`, `port = Tab`):** The clerk spends `1` archive read (`credit: 1 -> 0`, `reads_charged = 1`). Combining `Sort(Regular)` ($\{M, R\}$) with `Tab` (`Main` on $M$, `Annex` on $R$) resolves $q_B$:
   - On $M$: `WriteDenied` (`book = [0]`), routed to a write-only audit sink while carrying `TabRead(key, Main, Some(Regular))`.
   - On $R$: `Agrees` (`book = [0]`).
2. **Handoff (Cut $2 \to$ Cut $3$, `work = Sealed`, `credit = 0`, `grant = true`):** Direct Cut-3 desk evidence collapses (`cut3_plus_tab_still_obstructs_both`).
3. **Attempt 2 with intact carried evidence vs erased negative control:**
   - With carried evidence intact, Cut 3 resolves $M \to$ `Append [0, 1]` and $R \to$ `Agrees [0]` at `0` additional archive reads (`reads_charged = 1`).
   - With carried evidence erased (`PaidEvidence::None`) AND the attempt-1 note kept inside the write-only audit sink, Cut 3 reaches identical states across $M$ and $R$ (`work = Sealed`, `carried_evidence = None`, `book = [0]`) and fails uniformly with `BudgetExhausted`.

### 5.1 Attempt-1 Audit Note Exposure (`pre_retry_handoff_branch_and_leaked_note_separation`)

Because Attempt 1 returns `WriteDenied` on $M$ and `Agrees` on $R$, any participant or retrying desk allowed to inspect the Attempt-1 audit note could distinguish $M$ from $R$ on `Regular` lane even after erasing carried evidence (`firstAttemptDeniedNote .M ≠ firstAttemptDeniedNote .R`). Deleting a designated evidence packet does not establish loss unless the whole accessible handoff (including logs and routing metadata) omits that distinction (`IDA-O03`).

### 5.2 Root-relative and token consistency

The revised fixed procedure checks consistency of carried evidence against the protected root (`IDA-D02`). The separate Lean verifier entails agreement of the docket key, digest, question fields and arithmetic tag with its equation. The tag uses the token’s supplied cut. The verifier has no independently expected cut. Cryptographic unforgeability, freshness, and composition of `verifySealedToken` with `executeBlindReview` remain open (`IDA-S01`).

## 6. Archive Custody, Correspondence, and Access Separation

Whether records remain recoverable is **interface-dependent** (`IDA-A01–A03`). Internal desk coarsening from Cut 1 to Cut 3 does not destroy recoverability for a reader with keyed access to cumulative Cut-1 intake emissions (`alignedArchive` preserves both $q_A$ and $q_B$). Conversely, four distinct failure mechanisms break recovery or revision while raw bands may still exist somewhere:

1. **Missing data (`MissingArchiveRow`):** Cut-1 entry absent for `key` (or stored only under another key `"S7/other"`).
2. **Broken correspondence (`BrokenCorrespondence`):** All raw bands $\{L, M, R\}$ exist in the archive store, but docket keys are stripped (`None`), duplicated, or mismatched (`foreign_tab_read`).
3. **Access denial (`AccessDenied`):** Archive row and `ArchiveRoot` are valid, yet `PortKind::Denied` bars the terminal lookup without spending query credit (`credit: 1 -> 1`).
4. **Coherent store forgery vs protected root (`Conflict`):** Store-local self-consistency (`digest == docket_digest(key, band)`) accepts coherent replacement `(M, docket_digest(key, M))` on true $R$. Checking against an externally protected `ArchiveRoot` pin (`pinned == docket_digest(key, true_band)`) rejects the replacement as `Conflict` (`protected_root_catches_coherent_store_forgery`).

## 7. Observer completion

Given a finite case list, initial report, total probe replies, target and fallback answer, a fixed panel decodes the target exactly when it separates every target-distinct pair tied by the initial report (`IDA-P01`). In the three-case example, target `(0,1,1)` has singleton separators for pairs (0,1) and (0,2). The ban on buying both probes leaves a split in every legal panel. Replacing the second probe by the target makes a legal singleton sufficient (`IDA-P03`).

**Path billing** charges the largest branch sum. **Union billing** charges each distinct probe identity occurring anywhere in the plan once. With three unit-cost probes and four worlds, the displayed tree reads group then low or high and decodes in two steps. Every decoding panel and every decoding tree uses all three probe identities in its support. Agreement on all queries allowed in a tree gives agreement of its output. The union of queries must itself be legal and readable before it can be issued as one static panel (`IDA-P04`, `IDA-P05`).

The Strict/SignedOff and per-fibre Lean declarations prove facts about their specified tables. The six global, per-initial-fibre and adaptive optima under the two bills are a broader argument and Rust solver contract. Prerequisites use sequential ordering. Partial-target loading, unique-ID validation and typed errors belong to the submitted Rust implementation. The finite joint-support theorem proves disjointness **and** equality of both full Boolean coordinate marginals (`IDA-P09`). [Observer declarations](../../../../lean4/CognitiveWarfare/ObserverCompletion.lean)

### 7.1 Observer Implementation Repairs (`IDA-D01`, `IDA-D04`, `IDA-D05`)

Three defects in the observer solver contracts are repaired in the maintained `inquiry-boundary` crate. The submitted overlay is the historical source of those repairs. `strong_control` stays in the maintained crate:
- **`IDA-D01` Duplicate Probe IDs:** Previously, `validate()` allowed duplicate `ProbeSpec.id` entries with matching fields while prerequisites indexed vector positions and union cost deduplicated by `id`. On a 4-probe instance with two identical `id = 0` prerequisite probes gating two informative probes (`id = 1, 2`), path cost was $T_{\text{path}} = 4$ while union cost was $T_{\text{union}} = 3$, breaking $T_{\text{path}} \le T_{\text{union}}$. `ObserverInstance::validate` now rejects matching duplicate IDs with `Err("DUPLICATE_PROBE_ID")` (distinct from `Err("INCONSISTENT_PROBE_ID")` for mismatched fields), removing this duplicate-ID witness (`test_ida_d01_duplicate_probe_id_rejected_and_billing_inequality`).
- **`IDA-D04` Panel Legality Alignment:** `panel_decodes_rows` previously accepted co-present prerequisite probes inside a single mask whereas `solve_global_panel`, `solve_per_fiber_panel`, and `solve_all_comparators` excluded any probe with `prerequisite[j].is_some()`. `panel_decodes_rows` now forbids prerequisite-gated probes consistently with the panel optimizers, while `transcript_decodes_rows_unlocked` separately exposes co-present transcript checking (`test_ida_d03_d04_d05_not_reviewed_panel_prereq_and_typed_errors`).
- **`IDA-D05` Typed Scope & Evaluability Errors:** `solve_all_comparators` previously panicked via `assert!(inst.probes.len() <= 16)` even though `validate()` accepted up to `63` probes, and invalid requests collapsed into `PanelVerdict::Impossible` / `None`. `ObserverError` now reports typed failures (`Validation`, `EmptyEvalRequest`, `RowOutOfRange`, `TargetOutOfRange`, `TargetUnevaluable`, `CatalogTooLargeForExhaustive { len, max }`) via `validate_eval_request`, `solve_global_panel_checked`, `solve_per_fiber_panel_checked`, `solve_adaptive_with_budget_checked`, and `solve_all_comparators_checked`.

### 7.2 Benchmark adequacy and conditional preservation

Let `D(K,q)` be the ordered pairs of cases in `K` with different `q` answers. Warrant means that equal reports inside `K` have equal target answers. For **every report `r : α → Option α`**, benchmark warrant implies external warrant exactly when `D(K_ext,q_ext) ⊆ D(K_bench,q_bench)`. The statement assumes decidable equality on `α` and both target types, plus decidable benchmark membership. It places no finiteness condition on `α` and no decidability requirement on external membership (`IDA-C10`).

For necessity, an uncovered external pair can be tied by a report that returns `none` on that pair and `some z` elsewhere. A restricted report family may omit this witness. If the external target takes two different values on its scope, each external case differs from some other case, so pair coverage requires every external case to belong to the benchmark. This is exact distinction coverage. Sampling and statistical generalization require separate terms.

If the anchor covers the external pairs and every report in a supplied list warrants the anchor, every listed report warrants the external target (`IDA-C11`). For one step, if the predecessor warrants the anchor, equality under the successor on that scope must imply equality under the predecessor (`IDA-C12`). The theorems assume these conditions. Constructing an update process that meets them remains open. DER-14900 is related by subject and has no formal bridge here. [Warrant declarations](../../../../lean4/CognitiveWarfare/BenchmarkWarrant.lean)

### 7.3 Finite scoring examples

On three specified reports the assigned scores are 1,2,3 and the assigned conflicts 1,0,0. The two external targets have recovery counts 2,1,0. A faithful report/grader pair and a constant pair can also emit the same three passes while their external warrant differs. The finite examples specify their stages directly. [Finite counterexamples](../244_prescribed_self_scores_and_external_recovery/cand-05_scoring_examples.md)

## 8. Capability Diagnosis Limits and Split-Fiber Counterexamples

1. **Public Sort Underdetermination (`capability_diagnosis_indistinguishable_from_public_sort`):** On $\{M, R\}$ at Cut 2, `publicSortSignature` emits `(.regular, false, 2)` identically across writable, write-denied, and zero-credit configurations.
2. **Decisive Fixed-Grant Split-Fiber Counterexample (`grant_fixed_credit_splits_capability`):** Holding the observed `writer_grant = true` fixed on $(M, q_B, \text{Cut } 2)$ while varying `credit` between `1` and `0` leaves the observed grant and public sort identical, while splitting execution between `Append [false, true]` (`credit = 1`) and `BudgetExhausted [false]` (`credit = 0`). Distinguishing a fixed policy's failure from the nonexistence of any permitted successful policy additionally requires specifying the whole accessible interface (absence of free side channels).
3. **Credit-Zero Collapse (`credit_zero_defeats_grant_only_diagnosis`):** At `credit = 0`, changing `grant` from `true` to `false` leaves output `[false]` and `budget` identical.
4. **Schema Staleness & Repair $\neq$ Diagnosis (`stale_keep_refutes_schema_diagnosis`):** `Keep` (`"red"`) and `StaleKeep` (`"blue"`) share `hasTokenSlot = true` and `writerGrant = true` yet execute `[false, true]` vs `[false]` (`InquiryBoundary.present_can_be_invalid`). Injecting `live_read` at `budget = 1` repairs `Drop` post-hoc without certifying prior retention.

---

## 9. Two-attempt soundness and observation windows

In the maintained institutional model, `blind_retry_operational_theorem` executes the first review, hands the resulting state to the next desk, and executes the retry. On M the carried retry appends after a write denial. On R both attempts agree. Each trace charges one archive read in total. With the carried packet erased, the specified retry exhausts its budget on both cases (`IDA-O07`).

For the delivered `qB` task, `blind_append_receipt_sound` assumes honest work at the supplied cut, initial book `[false]`, a present archive row recording the actual band and its matching digest, and the matching protected root. Cut, credit, grant, port, packet, prior read count and the carry-on-denial flag are parameters. If this review appends, `qB actual = true`, the writer has a grant, and the final book is `[false, true]` (`IDA-O11`). Until a source-bound refinement relation exists, agreement of these Lean and Rust traces is finite conformance. [Promotion register](docs/integration_candidates.md)

The three-cut fixture holds the questions and carrier fixed. Published batch counts are 1, 2, 3. Desk recovery counts are 2, 1, 0, while a reader with keyed access to the intake archive recovers both questions at all three cuts. On M, the capable and erased configurations have identical recorded public transcripts **before the final review**. Their final books then differ. The erased M and R configurations agree **through the recorded final outcome**, including the budget-exhausted disposition, read count and book `[false]`. Their first-attempt notes are visible only to the audit sink (`IDA-O08`). [Reviewed Lean sources](receipts/promotion/submitted_sources.json)

## 10. Synthetic benchmarks and protocol

On 27 single-turn fixtures, the checklist, source-checking competitor and warrant-audited evaluator made 21, 3 and 0 wrong decisions. On eight synthetic three-turn CI trajectories the counts were 5, 2 and 0. Comparison class: those named fixtures, scorers, and per-case budgets. The counts are scheduled results on that class. They are not an attained optimum and not a bound on other evaluators. [Single-turn record](receipts/promotion/single_turn.json) · [Three-turn record](receipts/promotion/multi_turn.json)

The prepared AST-07 public-media protocol has a checked configuration and zero collected articles. Its proposed cohort cap is 100 and its minimum number of annotators is two. The historical causal thesis remains not established. [AST-07 protocol](../246_a_checked_media_protocol_with_zero_articles/ast07_media_protocol_preregistration.md) · [Protocol validation](receipts/promotion/ast07.json)

## 11. Program standing on this tree

The historical base commit is `25f6b6b2db89bb77b968e6746528e0d95a805cb0`. The maintained Rust port is `3c9ad3f89ad7ff2a06bd60dd8d305ea0fe9275a9`. This section depends on the knowledge-transfer replay tools and the institutional port in the same tree. `omega_engine_applications/omega_codex_apps/codex_search/omega_memory.sqlite3` is absent, so no atlas packet was read. That absence is not a proof. DER-10608 and DER-10609 keep their existing narrow results. No new DAG node was added. The [synthesis report](synthesis_report.md) collects the correction and diagnosis interface, the benchmark theorem, the synthetic fixtures, the zero-data protocol, and the milestone dispositions in this section.

M1. One Rust review step and the following handoff were executed on the maintained fixtures, including an absent ticket, a malformed packet, a stale row, exhausted credit, and a denied write. Both implementations return `NotReviewed` on an absent ticket, and a delivered agreement still returns `Agrees`. No relation was defined that covers tickets, packets, roots, observations, dispositions, books, and read charges for every input in a declared domain. Cross-language trace agreement is finite conformance. The next stronger inference, a source-bound refinement theorem, is obstructed by the missing relation.

M2. The accessible arguments in the executed fixtures are the archive row, the root, the audit-sink note, the port, the public sort, and the priced read. Capable and erased M agree before the final review. Erased M and R agree through the recorded final outcome. A leaked note or a distinguishing root breaks the applicable equality on those fixtures. The six global, per-fibre, and adaptive optima under both bills remain a written argument plus the finite witnesses already in `CognitiveWarfare.ObserverCompletion`. A general inequality for every optimizer is unresolved.

M3. No warrant-preserving updater was constructed. The existing synthetic scores stay on [single_turn.json](receipts/promotion/single_turn.json) and [multi_turn.json](receipts/promotion/multi_turn.json). Changed-target and self-score examples remain the finite witnesses `rsi_unanchored_self_score_improves_while_adequacy_degrades` and `rsi_self_trace_indistinguishable_from_adequate_update` in the checked-in fixture module. An independent comparator for provenance-disjoint held-out cases was not frozen.

M6 stays the zero-data preregistration. No articles were collected and no annotations were produced. A collection edition is out of scope. [AST-07 protocol](../246_a_checked_media_protocol_with_zero_articles/ast07_media_protocol_preregistration.md)

M7 is unimplemented. Accepted token fields agree with the pinned row. No authentication protocol was selected.
