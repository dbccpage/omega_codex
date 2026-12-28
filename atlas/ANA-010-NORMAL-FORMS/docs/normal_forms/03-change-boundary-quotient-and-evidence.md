---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Change, boundary quotients, and evidence

## Abstract

Boundary-quotient normal form is the corpus's name for incremental repair of a declared query boundary under change-data-capture events. The theory page states it as a cochain quotient. The studio implements one bounded simulator. The evidence-family contracts are the receipts, ledgers, and schema-totality profile that the repair and transport stories refer to. This paper keeps those layers separate.

## 1. The quotient

`wiki/Theory-and-Cochain-Substrate.md` defines, over an admitted boundary `∂Q`, a defect `ω` in `C^1` and the quotient `Q^1 = C^1 / im(d^0)`. Exact defects repair by a local potential. Closed residuals recompute. A failure of `d^1 ω = 0`, or a missing before-image, refuses. `docs/research_forum/README.md` uses the same quotient, written there as `Q^1 = C^1 / im(d_0)`, as the SimpleCache thesis: certified in-place repair, certified preservation when the event misses the boundary, and certified refusal with an invalidation certificate otherwise. That forum compares the pattern with cache-aside stores, full differential-dataflow maintenance, and partially evaluated dataflow proxies. The forum's prices, TCO percentages, and deployment sketches are in `01_executive_whitepaper.md` and `03_commercial_upgrades.md`. `docs/PROJECT_STATUS.md` says research-forum scenarios remain subject to their stated assumptions, and that claim-word checks do not establish correctness.

## 2. Change-family contracts

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.change.bqnf` | BQNF | proposed | absent | draft | no | silent under-invalidation / uncertified local repair during incremental maintenance |
| `nf.change.bqnf_fermion_sign` | BQNF-FSIGN | proposed | executable | active | — | uncertified sign cancellation or laundering exponential sign variance into gauge without an explicit involution witness |
| `nf.change.rational_quotient` | RATIONAL_QUOTIENT | proposed | executable | active | — | Different representatives of a declared equivalence class appearing as distinct normal representatives |
| `nf.change.sign_switching` | SIGN_SWITCHING | proposed | executable | active | — | Different representatives of a declared equivalence class appearing as distinct normal representatives |
| `nf.coda.gbqnf` | GBQNF | established | executable | draft | — | unclassified state drift, silent non-commuting transformations, or uncertified local patching without coboundary exactness |
| `nf.mssn.bqnf` | MSSN-BQNF | proposed | executable | draft | no | uncertified local repair / unverified coboundary lift during MSS-N level transitions and cycle repairs |

`nf.change.bqnf` is the general contract and is draft. `nf.coda.gbqnf` is the generalized form and is marked established and executable. `nf.change.rational_quotient` and `nf.change.sign_switching` are proposed sections marked executable. `nf.mssn.bqnf` ties the quotient to the minimal symbol system. `nf.change.bqnf_fermion_sign` is an instance, not the physics-family Regge or CDT series. The duplicate YAML for `nf.physics.bqnf_fsign` lives beside the BQNF fixtures under `normal_forms/bqnf/` and is counted in paper 06 because its `identity.family` is `representation`.

`normal_forms/README.md` describes GBQNF, for the Symbol Game runtime, as tracking exact, closed, and open residual classes: a defect is repairable when it is exact.

## 3. The simulator that actually runs

`docs/CORRECTNESS_SCOPE.md` bounds `POST /api/bqnf/simulate`. The model is one declared sales relation, grouped by `region`, with finite numeric `amount`, the aggregates SUM, MIN, and MAX, and an optional status predicate. Unsupported boundary shapes return HTTP 400. Only a certified, evidence-sufficient Repair mutates state. Unrelated relations and inactive predicate rows preserve state. Duplicate sales are a multiset. The simulator does not deduplicate events, store durable offsets, or replay transactions. Region deltas replay grouped totals and counts. They are not an extremum or quantile reconstruction certificate. Quantile membership uses exact half-open comparisons on stored float bounds, `lower_bound <= amount < upper_bound`, and refuses a width with no representable nondegenerate base interval. The cited tests are `tests/test_streaming_correctness.py` and `tests/test_quantile_boundaries.py`. Passing them is the scope of that file, not a general stream-complexity bound. The same file says extremum lookup complexity is not an end-to-end stream bound.

`normal_forms/README.md` places the exact predicates in the domain package and names `bqnf_repair.py`, `bqnf_extrema.py`, and the domain validator as the local machinery. The web route is `web/app.py`, `POST /api/bqnf/simulate`.

## 4. Evidence contracts

The evidence family is the receipt layer: dual witness, refusal receipt, CDC evidence, certificate, deterministic data-flow architecture, loss ledger, provenance, and the SQL totality profile.

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.ddc.dual_witness` | DWNF | established | executable | active | no | primal-only defect claims without dual circulation certificates, or unprincipled tie-breaking overriding primary defect worsening |
| `nf.ddc.refusal_receipt` | RRNF | established | executable | active | no | untyped failure states, unhandled execution crashes, state-mutating refusals, or unconstrained retry loops |
| `nf.evidence.cdc` | CDCEF | proposed | absent | draft | no | uncertified write events |
| `nf.evidence.certificate` | CertF | proposed | absent | draft | no | uncertified representation transport |
| `nf.evidence.ddanf` | DDANF | proposed | absent | draft | no | a trace that cannot be replayed to the same state hashes and the same defect vectors |
| `nf.evidence.loss_ledger` | LLF | proposed | absent | draft | no | unledgered erasure |
| `nf.evidence.provenance` | ProvF | proposed | absent | draft | no | unprovenanced tuple derivation |
| `nf.operational.schema-totality` | SQL-TOTAL | — | — | active | no | Null identity, vacuous coverage, duplicate or foreign candidates, and unverified reconstruction. |

`nf.operational.schema-totality` preserves the invariant that every source table has total keys and that declared-key projections are lossless, with coverage exact in set and cardinality. Its non-claims say that SQL coverage does not prove an externally supplied verifier verdict, that storage scalars do not establish semantic atomicity of JSON or CSV, that undeclared dependencies are not inferred, and that key-plus-one-attribute projections do not certify unrestricted 6NF. `normal_forms/loss_ledgers.md` is the prose companion for loss ledgers. The theory page requires a sealed loss entry, trigger `coda_mur.unmapped_field_drop`, before a field drop is admitted.

## 5. Contract obligations, and a separate wording disagreement

The contract file is [`normal_forms/nf.change.bqnf.yaml`](../../normal_forms/nf.change.bqnf.yaml), `identity.id` `nf.change.bqnf`. Its `proof_obligations` declare two theorem-shaped ids:

| Obligation | Section | Declared status | Atlas row | Atlas status |
| --- | --- | --- | --- | --- |
| `bqnf.boundary_exactness` | 6.1 | `theorem_shaped` | `bqnf.obligation.boundary_exactness` | `OPEN` |
| `bqnf.boundary_repair_soundness` | 6.2 | `theorem_shaped` | `bqnf.obligation.boundary_repair_soundness` | `OPEN` |

The contract itself has `theory_status: proposed`, `status: draft`, and `verification_status: absent`. The obligation map is [`dag/derivations/bqnf/obligation_map.json`](../../dag/derivations/bqnf/obligation_map.json). The Lean residual theorem, the Rust checker, and the simulator replay are narrower claims. They do not discharge either obligation. Their prerequisites do not include these rows, and these rows do not depend on them.

The developer skill is a different source. At anomalon `703dd6de38ecd1b244f19811f2957f781538e687`, `omega_engine_operads/skills/techne-code-normal-forms-developer/SKILL.md` expands BQNF as "BigQuery Normal Form" and describes append-only change-stream deduplication. That sentence is the source disagreement `src.disagreement.bigquery_wording`. It is not the definition in the contract, and it is not a proof dependency. `wiki/Home.md` and `wiki/Theory-and-Cochain-Substrate.md` use Boundary-Quotient Normal Form, which is the name in the YAML. The reviewer skill lists category confusion between classical relational forms and change-stream repair as a high-severity defect. The tester skill stays with the cochain side: it asks for out-of-order CDC, duplicate mutation keys, timestamp jitter, and watermark checks against the boundary-quotient repair.

## Sources

`wiki/Theory-and-Cochain-Substrate.md`. `wiki/Home.md`. [`normal_forms/nf.change.bqnf.yaml`](../../normal_forms/nf.change.bqnf.yaml), obligations `bqnf.boundary_exactness` and `bqnf.boundary_repair_soundness`. `normal_forms/nf.coda.gbqnf.yaml`. `normal_forms/nf.evidence.*.yaml`. `normal_forms/nf.ddc.dual_witness.yaml`. `normal_forms/nf.ddc.refusal_receipt.yaml`. `normal_forms/nf.operational.schema-totality.yaml`. `normal_forms/loss_ledgers.md`. `normal_forms/README.md`. `docs/CORRECTNESS_SCOPE.md`. `docs/research_forum/README.md`. `docs/PROJECT_STATUS.md`. `web/app.py`. The three techne skills, pinned in [paper 00](00-reading-note.md).

---

# Change and quotient obligations entered

AuthorityEffect: None. `certified_implies_authorized: false`.

Mapped slice claims do not discharge these obligations. A declared chain is not a `depends_on` edge. `verification_status` stays on the contract. Atlas status stays `OPEN` where the contract says `executable` or `upstream_theorem`.

| Obligation | Contract | Section | Declared status | Node | Atlas status |
| --- | --- | --- | --- | --- | --- |
| `gbqnf.stokes_nilpotence_identity` | `nf.coda.gbqnf` | `lean4/Derivation/BoundaryCancellation.lean` | `upstream_theorem` | `obl.gbqnf.stokes_nilpotence_identity` | `OPEN` |
| `gbqnf.coboundary_repair_soundness` | `nf.coda.gbqnf` | none | `upstream_theorem` | `obl.gbqnf.coboundary_repair_soundness` | `OPEN` |
| `mssn.bqnf.nilpotence` | `nf.mssn.bqnf` | `13.3 (the explicitly declared triangle face)` | `theorem_shaped` | `obl.mssn.bqnf.nilpotence` | `OPEN` |
| `mssn.bqnf.exactness_solvability` | `nf.mssn.bqnf` | `13 (finite examples; general exact-solver obligations remain separate)` | `theorem_shaped` | `obl.mssn.bqnf.exactness_solvability` | `OPEN` |
| `mssn.bqnf.receipt_unverified_firewall` | `nf.mssn.bqnf` | `Source and wire boundaries` | `theorem_shaped` | `obl.mssn.bqnf.receipt_unverified_firewall` | `OPEN` |

`gbqnf.coboundary_repair_soundness` has no section. Its contract statement, whitespace collapsed, is: An exact defect (omega = d0 alpha) preserves target state invariants under incremental repair.

`nf.coda.gbqnf` has `theory_status: established`, `contract_status: draft`, and `verification_status: executable`. `nf.mssn.bqnf` has `theory_status: proposed`, `contract_status: draft`, and `verification_status: executable`. Neither label closes the rows above. The declared refs, including `19L57G1` and `lean4/Derivation/BoundaryCancellation.lean`, are not derivation edges.

`nf.mssn.bqnf` writes nilpotence both as `d1 . d0 == 0` in the preserved invariant and as `d1 . d2 == 0` in a validation criterion. `obl.mssn.bqnf.nilpotence` does not choose between those readings and does not record a proof.

## Already in the DAG

| Obligation | Contract | Section | Declared status | Node | Atlas status |
| --- | --- | --- | --- | --- | --- |
| `bqnf.boundary_exactness` | `nf.change.bqnf` | `6.1` | `theorem_shaped` | `bqnf.obligation.boundary_exactness` | `OPEN` |
| `bqnf.boundary_repair_soundness` | `nf.change.bqnf` | `6.2` | `theorem_shaped` | `bqnf.obligation.boundary_repair_soundness` | `OPEN` |

These two stay open. This addendum does not re-emit `obl.bqnf.boundary_exactness` or `obl.bqnf.boundary_repair_soundness`. `nf.change.bqnf` has `theory_status: proposed`, `contract_status: draft`, and `verification_status: absent`. The Lean residual, the Rust checker, and the simulator replay do not discharge either obligation.

## Contracts with no obligation node

| Contract | File | proof_obligations |
| --- | --- | --- |
| `nf.change.bqnf_fermion_sign` | `normal_forms/nf.change.bqnf_fermion_sign.yaml` | key absent |
| `nf.change.rational_quotient` | `normal_forms/nf.change.rational_quotient.yaml` | key absent |
| `nf.change.sign_switching` | `normal_forms/nf.change.sign_switching.yaml` | key absent |
| `nf.evidence.cdc` | `normal_forms/nf.evidence.cdc.yaml` | empty list |

No node was invented for a missing or empty `proof_obligations` list. There is no `normal_forms/nf.change.bqnf_fermion_sign.yaml`. The fermion-sign contract is `normal_forms/nf.change.bqnf_fermion_sign.yaml`.

## Source disagreements recorded beside the obligations

These rows are `PROSE_ONLY`. They are not proof dependencies, and they do not close the open obligations above. `src.disagreement.bigquery_wording` is already in the DAG and is not re-emitted.

| Node | Atlas status | What disagrees |
| --- | --- | --- |
| `src.change.wiki_nonclaim_wording` | `PROSE_ONLY` | Wiki canonical YAML rewrites five non-claim or withdrawal sentences. |
| `src.change.bqnf_example_complexity` | `PROSE_ONLY` | The BQNF worked example states an O(1) scan-free repair and places the coboundary equality in Q1. |
| `src.change.mssn_treatise_subject` | `PROSE_ONLY` | The MSSN-BQNF deep-dive describes CDC view maintenance rather than the pinned K0 contract. |
| `src.change.cdc_treatise_subject` | `PROSE_ONLY` | The CDC deep-dive describes in-motion stream compaction rather than the at-rest evidence form. |
