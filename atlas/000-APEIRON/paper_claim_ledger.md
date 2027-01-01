# Apeiron I · Claim ledger

[Paper](paper.md) · [Checks and provenance](paper_change_log.md) · [Lean](lean4/Apeiron.lean) · [Rust](code/rust/src/main.rs)

These identifiers are local to the paper and change no DAG status. Labels: **ESTABLISHED** (published mathematics), **PROVED** (Lean in this folder), **CHECKED** (finite computation in this folder), **ASSUMED**, **CONJECTURE**, **REFUTED**, **OPEN**. A PROVED label covers the Lean statement only, never a philosophical reading of it.

## Part A · Relation to Aleph

### AP-00 · The first draft's object layer duplicates Aleph

**Status** PROVED for the identifications, CHECKED by reading for the rest.

**Statement** `Terms.run`, `Same`, `coarsest`, `Row`, `view`, `act`, `row_eq`, `replay` and `descends` duplicate `BehavioralQuotient` or are `Quotient.lift`. Aleph itself carries three copies of finite-word execution (`BehavioralQuotient.run`, `DRE.run`, `Aleph.IR.evalWord`) and of agreement (`BehavioralEq`, `DRE.obsEq`, `equivD` with one reading).

**Holds On (Terms)** The Aleph files at their current paths. None has changed since `8d51e6fb`.

**Lean** [Agree.run_copies, Agree.same_copies](lean4/Apeiron.lean#L24-L42). Verdicts per row are in [paper §3](paper.md#3-relation-to-existing-aleph-mathematics).

**Use** Known-answer AlephIR consolidation fixture: three Aleph definitions that a correct consolidation should identify. The three Aleph implementations are deliberately left unconsolidated (Jeremy, 2026-12-30).

## Part B · Retained formal results

### AP-01 · Forgetting down to a record (R1)

**Status** PROVED.

**Statement** A record factors into the behavioral quotient iff equal records imply agreement after every continuation. No stability is required.

**Holds On (Terms)** Aleph's `action`, `observe`, finite words including the empty word. The record need not be updatable.

**Extends** `BehavioralQuotient.comparisonMap`, which needs a stable congruence.

**countermodel** On a constant trace the flag "length is two" decodes every answer, while lengths 0 and 1 share a flag and their successors do not.

**obstructs** Decodability does not give an update rule.

**Lean** [Agree.factors](lean4/Apeiron.lean#L44-L61).

### AP-02 · Revision by one reading and one operation (R2)

**Status** PROVED. Strict refinement iff a broken pair: classical consequence, stated in prose.

**Statement** Agreement is unchanged under all mixed words iff the new reading agrees and the new operation preserves agreement on every old agreeing pair.

**Holds On (Terms)** Old readings and instructions retained. One added operation and one added reading, either of which can be trivial.

**Extends** `ContextualCongruence.equivD_union` (reading half), `ObservationalAdequacy.induced_iff_factors` (one map).

**countermodel** A concealed switch that ordinary presses ignore, plus an instruction that sets the phase from the switch, separates two copies of the same old phase.

**obstructs** An old quotient need not carry a new operation.

**Lean** [Agree.extAct … Agree.revision](lean4/Apeiron.lean#L63-L96).

### AP-03 · Two carriers (R3) and its vacuity

**Status** PROVED.

**Statement** Every old match survives an added instruction pair and reading pair iff the two cross-carrier tests hold. With no old match both sides hold for any proposal.

**Holds On (Terms)** Shared instructions, native implementations on separate carriers, comparable readings. Matches quantified over all positions.

**Extends** Two-carrier analogue of `DRE.Safe`, with an iff.

**countermodel** For carriers with no matching pair, `bilingual_vacuous` certifies an arbitrary proposal.

**obstructs** A use of `bilingual` without a matched pair certifies nothing. The lamp example supplies one in AP-08.

**Lean** [Agree.Match, Agree.bilingual, Agree.bilingual_vacuous](lean4/Apeiron.lean#L98-L140).

### AP-04 · Products of histories (R4)

**Status** ESTABLISHED (two-sided syntactic congruence). Lean check PROVED.

**Statement** Classes multiply by concatenation iff agreement is stable under every prefix.

**countermodel** Suffix test $ab$: $\epsilon$ and $b$ agree, $a$ and $ab$ do not.

**obstructs** Right stability does not give left stability. Minimal and exact does not mean generative.

**Lean** [Words.append_run, Words.product_iff](lean4/Apeiron.lean#L144-L181).

### AP-05 · Three records from four marks (R5)

**Status** PROVED.

**Statement** Any deterministic realization of $1001$ has three distinct first records. With at most three records it repeats with period three, and a cycle attains this. A foil agrees through index five and differs at six.

**Holds On (Terms)** Unary trace; equal records imply equal report and equal successor; distinct reachable records counted.

**countermodel** The foil `if n < 6 then pulse n else false`.

**obstructs** Finite data never certify the cycle without a capacity term.

**Lean** [Pulse.three … Pulse.finite_ambiguity](lean4/Apeiron.lean#L185-L256).

### AP-06 · Cost of the first departure (R6)

**Status** PROVED. Table CHECKED.

**Statement** A rival agreeing below $N\ge3$ and differing at $N$ needs $N-1$ reachable records. A missed flash attains this.

**Holds On (Terms)** As AP-05, with a fixed width-$d$ prediction rule.

**Extends** `SeparatedWordsStateBound` uses the same counting step. Here the separated family is produced by a failed predictor.

**countermodel** Five records labelled $10010$ with a final self-loop fit $100100$ and predict 0.

**obstructs** Learning a true exception can raise the least record count while an available program grows only by an encoding of $N$ (Hypothesis I: compression measures diverge).

**Lean / Rust** [Pulse.Tracks.shift … Pulse.five](lean4/Apeiron.lean#L258-L327). Rust: `smallest_dissent_has_five_reachable_records`, `delayed_flash_bound_across_ten_prefixes`.

### AP-07 · Two shortest translations (R7)

**Status** PROVED. Search CHECKED.

**Statement** $pq$ and $qp$ match every repetition of $a$ from reset, no shorter word does, and the probe $p$ separates them after one use.

**countermodel** The two words induce opposite cycles conjugate by the swap of the dark positions.

**obstructs** Minimal length and agreement on every original observation do not select a translation. The observations do not fix which probe is meant.

**Lean / Rust** [Pulse.p … Pulse.no_shorter](lean4/Apeiron.lean#L329-L365). Rust: `search_checks_all_seven_words`, `probe_separates_translations_that_match_forever`.

### AP-08 · Non-vacuous instance of R3

**Status** PROVED.

**Statement** Both translations `Match` the left device at the reset pair for every word over the shared one-letter alphabet.

**Lean** [Pulse.reset_match](lean4/Apeiron.lean#L367-L387).

### AP-09 · Incomparable learners (R8)

**Status** PROVED.

**Statement** On one device, the learner (press $q$, read lamp) merges early and late but separates flash and early. The learner (no instruction, read "is late") does the reverse.

**Holds On (Terms)** Both learners act on one supplied carrier, so a common refinement exists. Without a shared carrier, inclusion is undefined.

**Lean** [Pulse.isLate, Pulse.learners_incomparable](lean4/Apeiron.lean#L389-L411).

## Part C · The five hypotheses

| ID | Claim | Status | Basis |
|---|---|---|---|
| H1-a | Every learning event reduces the minimum deterministic record count | REFUTED | AP-06 |
| H1-b | Record count and an available program length diverge ($Q_N$: $N-1$ records, program $\le c+\lceil\log_2(N+1)\rceil$ in a fixed language; no lower bound claimed) | PROVED (records) / ESTABLISHED (upper bound) | AP-06, paper §5 |
| H1-c | Record count and proof length come apart | ESTABLISHED | Maruyama–Seya |
| H1-d | Every learning event reduces description length | OPEN as formulated | needs a description language and a learning-event definition |
| H1-e | Myhill–Nerode: existence and form of the minimal deterministic representation | ESTABLISHED | identification, computability, cost and termination are separate; $L^*$ settles them for one query protocol on regular targets |
| H1 | Learning and compression are one phenomenon, or closely connected | OPEN | — |
| H2-a | Learners can have incomparable distinctions | PROVED | AP-09 |
| H2-b | Different internal representations with identical results on shared comparisons | PROVED | AP-07, AP-08 |
| H2-c | Accessible mathematics is part of one universal collection | ASSUMED | defined only after a joint instrument |
| H2-d | AlephIR can find useful representations hard for humans | CONJECTURE | needs a comprehension proxy fixed in advance |
| H2 | Accessible mathematics is a portion of a greater mathematics | OPEN | — |
| H3-a | Change of language = match from reset; different prediction = separating word (fixed shared comparisons) | PROVED | AP-03, AP-07 |
| H3-b | Comparisons give lower bounds and witnesses against merging; identifications need an economy term | PROVED (lamp setting) | AP-05, AP-06 |
| H3-c | In the lamp setting the cycle's necessity uses both a comparison and a record bound | PROVED | AP-05; constrains "world constraints alone" |
| H3-d | The shared comparisons are fixed by the world | ASSUMED / OPEN | — |
| H3 | Encountered regularities constrain mathematics | OPEN | — |
| H4-a | No common demand-preserving quotient exists on one deterministic carrier with jointly performable tests | REFUTED | `ContextualCongruence.equivD_union` |
| H4-b | No global section when tests are performable only in contexts | ESTABLISHED | Abramsky–Brandenburger; Aleph `PairwiseGlobalObstruction` |
| H4-c | Minimum length does not uniquely identify a translation | PROVED | AP-07; does not show absence of an optimum |
| H4-d | A canonical encoding, generative language or universally optimal representation exists where the common quotient does | OPEN | — |
| H4-e | Joint performance is the only route to a common quotient here | OPEN | — |
| H4 | No privileged global presentation | OPEN | — |
| H5-a | Extending a supplied deterministic system: failed substitution is necessary and sufficient for refinement of its agreement relation | PROVED | AP-02 |
| H5-b | Inside a supplied language, coarsening, products and symmetries arise without prior failure | PROVED (instances) | AP-01, AP-04, `Pulse.alignment`; silent on how the language was acquired |
| H5-c | Failed substitution is necessary / sufficient for concept acquisition generally | OPEN | — |
| H5-d | Failures drive most concept acquisition in practice | CONJECTURE | empirical, untested |
| H5 | Mathematics begins when substitution fails | OPEN | — |

A row that constrains a broad hypothesis does not refute it. Every broad hypothesis (rows H1–H5) is OPEN.

## Part D · Six properties

| ID | Separation | Status |
|---|---|---|
| P-1 | Compressible, not computable (halting set prefixes, Barzdin) | ESTABLISHED |
| P-2 | Computable, not compressible (finite objects only) | ESTABLISHED |
| P-3 | Short statement, every proof long | ESTABLISHED (Maruyama–Seya) |
| P-4 | Short program, long certificate | ESTABLISHED (Maruyama–Seya) |
| P-5 | Short expression, infeasible evaluation | ESTABLISHED |
| P-9 | Many records, short program ($Q_N$) | PROVED (records) / ESTABLISHED (upper bound only) |
| P-6 | Exact and minimal, not generative | PROVED (AP-04) |
| P-7 | Not discoverable without a new choice | PROVED (AP-05, AP-07) |
| P-8 | Comprehensible ≠ compressible | ASSUMED (no measure) |

## What remains open

O1–O6 in [paper §8](paper.md#8-unresolved-questions). The handover task, retention, the comparison of reports, the choice of trials and the ability to repeat them remain supplied. No result here derives them, and the endogenous rule questions associated with [DER-23](../../dag/derivations/01_pregenesis/der_23_slice_ix_supplied_generator_trace_and_radius_profile_collision.md#L67-L75) stay open.

---

## TRC — Two Rules consolidation (2027-01-01)

| ID | Claim | Classification | Owner |
|---|---|---|---|
| TRC-P01 | W/A/U distinction applies to undirected comparison; unobserved is not absent | NEW THEOREM (application of TRC-A05) | `TwoRulesConsolidation.ObstructionStatus` |
| TRC-P02 | Demand-preserving quotient can fail future enabledness/result preservation | NEW THEOREM (finite countermodels) | `Aleph.Discovery.Pfp.enablement_not_faithful` (E, owner `FutureFaithfulCompression`); `TwoRulesConsolidation.label_preserving_not_result_preserving` (R, three states) |
| TRC-P03 | Apeiron `AP-01/AP-02` labels "R1/R2" are not Aleph's Two Rules | CORRECTION (naming fence) | this ledger entry |
| TRC-P04 | Future-faithfulness implies emergence of orientation | REFUSED / UNRESOLVED (not claimed) | — |
