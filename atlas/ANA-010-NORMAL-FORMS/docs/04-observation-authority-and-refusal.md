---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Observation, authority, and refusal

## Abstract

A second cluster of contracts treats the reader as part of the state. Freshness, location, replica, provenance, and observer distinguishability are draft epistemic forms. A smaller set is marked executable: the epistemic quotient, the non-authoritative realization, the terminal partition, the epistemic-fibration security form, and the autopoietic self-reference refusal. All of them keep `certified_implies_authorized: false`.

## 1. The observer regime

`wiki/Home.md` asks whether a claim is fresh, provenance-chained, and distinguishable relative to observer `O_i`. `wiki/Observer-Relative-Ontology.md` is the long guide named from the home page for the table, relation, relvar, and boundary-relvar distinction, for observer-poset monotonicity, and for the governance wall. This paper does not restate that guide as a theorem. It records the contract register the YAML identity blocks actually carry.

Epistemic, authority, security, and recursion contracts:

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.ddc.terminal_partition` | TPNF | established | executable | active | no | post-terminal mutation, continuation past halting criteria, or conflating routing terminal verdicts with sovereign authority |
| `nf.coda.eqnf` | EQNF | established | executable | draft | — | authority laundering, ungrounded hype verbs, promotion of implementation tests to universal mathematical theorems, and arbitrary breaking of tied minimal models |
| `nf.epistemic.authority` | ANF | proposed | absent | draft | no | availability mistaken for truth |
| `nf.epistemic.cnf` | CNF | proposed | absent | draft | no | context smuggling |
| `nf.epistemic.efnf` | EFNF | established | absent | draft | — | external state leakage anomaly where unrepresented metadata affects operational verdicts, and non-retractive world extensions |
| `nf.epistemic.enf` | ENF | proposed | absent | draft | no | omniscience fiction |
| `nf.epistemic.freshness` | FNF | proposed | absent | draft | no | timeless truth |
| `nf.epistemic.location` | LNF | proposed | absent | draft | no | ghost locality |
| `nf.epistemic.nar_nf` | NAR-NF | established | executable | draft | no | shadow-authority leakage where downstream mathematical realizations R(S(n)) inject unforced structure into Genesis |
| `nf.epistemic.observer` | ObsNF | proposed | absent | draft | no | observer overreach |
| `nf.epistemic.odnf` | ODNF | proposed | absent | draft | no | frame-free global sameness claims |
| `nf.epistemic.onf` | ONF | proposed | absent | draft | no | agent laundering |
| `nf.epistemic.pvnf` | PvNF | proposed | absent | draft | no | authority hallucination |
| `nf.epistemic.replica` | RNF | proposed | absent | draft | no | false sameness |
| `nf.epistemic.snnf` | SnNF | proposed | absent | draft | no | unlocatable survivability |
| `nf.epistemic.state` | StNF | proposed | absent | draft | no | scalar state fiction |
| `nf.recursion.asrf` | ASRF | proposed | absent | draft | no | self-certification cycles where an actor certifies an artifact it produced, collusive identity masquerading, and cycles in the evaluation call graph |
| `nf.security.efnf` | EFNF | proposed | executable | draft | no | untyped projection drift, unverified policy adapters, conflation of data time with authorization time, or treating algebraic commutation as an autonomous autho… |

`nf.coda.eqnf`, Epistemic Quotient Normal Form, is the Symbol Game's four-point hygiene quad. `normal_forms/README.md` states it as supports, does not support, narrowest claim, and next test. It excludes over-claiming. It is marked established and executable, and its family is `epistemic` even though the id sits in the `coda` name. `nf.epistemic.nar_nf` is the non-authoritative realization and is likewise established and executable. The other epistemic ids, including authority, freshness, context, location, observer, distinguishability, orchestration, provenance, replica, stripe, and state, are draft. Their verification status is `absent`.

`nf.ddc.terminal_partition` is the authority-family contract. It is active, established, and executable. It is the terminal partition, not a grant of authority. `nf.security.efnf` is the epistemic-fibration envelope. `normal_forms/README.md` calls it an envelope firewall for packet validation and dialect separation. It is proposed, draft, and marked executable. `nf.recursion.asrf` refuses autopoietic self-reference in which the caller and the verifier collapse. It is proposed and draft, with verification absent.

## 2. What the reviewer skill requires of these pages

`techne-code-normal-forms-reviewer/SKILL.md` audits contracts against `smplx.nf.contract.v0` and `standard.yaml`. The defects it names are schema mismatch, an incomplete quadrilateral, a data posture outside `at_rest`, `in_motion`, and `in_transformation`, an unmapped terminal, authorization leakage (`authorized_by` not null, or `certified_implies_authorized: true`), category confusion, claim-hygiene breach, unearned verification, and index drift. Its sample size is 82 contract ids. This repository's wiki lists 112. The skill is a review procedure for a PFP tree, not a census of this checkout. Its receipt format still asks for the four-line hygiene quadrant on every reviewed id.

The same skill forbids treating a classical relational invariant as a change-stream repair or as a physical conjecture. Observation contracts sit in a third category: they constrain what a named reader may say about a carrier. They do not decompose a relvar, and they do not repair a coboundary.

## 3. Studio surface

`docs/MVP_SELECTION.md` selects four workbenches. The fourth is the AI loss-ledger context gateway. `web/app.py` exposes it as `POST /api/ai/lossledger`. `docs/PROJECT_STATUS.md` limits that workbench to whitespace-separated tokens. It is not a model tokenizer and it does not establish semantic preservation. `normal_forms/ai.py` is the module the plan-of-plans file associates with projection and freshness decorators. Those decorators are code in this repository. They are not the epistemic YAML contracts becoming executable.

## 4. Limits

Draft epistemic contracts with `verification_status: absent` are specifications of intended terminals. The home page's narrow claim covers schema conformance and the authorization flag. It does not cover a theorem that observer posets are monotone in every implementation. The next test named on the home page remains multi-stage composition, not a single-page unit check.

## Sources

`wiki/Home.md`. `wiki/Observer-Relative-Ontology.md`. `normal_forms/nf.epistemic.*.yaml`. `normal_forms/nf.coda.eqnf.yaml`. `normal_forms/nf.ddc.terminal_partition.yaml`. `normal_forms/nf.security.efnf.yaml`. `normal_forms/nf.recursion.asrf.yaml`. `normal_forms/README.md`. `techne-code-normal-forms-reviewer/SKILL.md`. `web/app.py`. `docs/MVP_SELECTION.md`. `docs/PROJECT_STATUS.md`. `docs/plans/plan_of_plans.md`.

---

## Addendum. Declared obligations in the local epistemic checkout

AuthorityEffect: None. `certified_implies_authorized: false`.

This addendum is written to be appended to the observation paper. It records the `proof_obligations` lists actually present in `normal_forms/nf.epistemic.*.yaml` and `normal_forms/nf.coda.eqnf.yaml` on the local checkout. The public wiki pin is `https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki`. Text below is from the local files, not from a network fetch. An empty list or a missing key is not an invented obligation. A declared obligation is not a discharge. `verification_status: executable` does not change the atlas status. Upstream `ref` and `section` fields are chain labels, not `depends_on` edges. `identity.contract_status` is `draft` on every row below. `identity.status` is also `draft` on every row.

### Register

| ID | Excluded anomaly | identity.status | theory_status | verification_status | proof_obligations |
| --- | --- | --- | --- | --- | --- |
| `nf.coda.eqnf` | authority laundering, ungrounded hype verbs, promotion of implementation tests to universal mathematical theorems, and arbitrary breaking of tied minimal models | draft | established | executable | `eqnf.claim_hygiene_invariant` (`declared_upstream`, ref `AGENTS.md`, section Claim Hygiene Rule) |
| `nf.epistemic.authority` | availability mistaken for truth | draft | proposed | absent | empty list |
| `nf.epistemic.cnf` | context smuggling | draft | proposed | absent | empty list |
| `nf.epistemic.efnf` | external state leakage anomaly where unrepresented metadata affects operational verdicts, and non-retractive world extensions | draft | established | absent | key absent |
| `nf.epistemic.enf` | omniscience fiction | draft | proposed | absent | empty list |
| `nf.epistemic.freshness` | timeless truth | draft | proposed | absent | empty list |
| `nf.epistemic.location` | ghost locality | draft | proposed | absent | empty list |
| `nf.epistemic.nar_nf` | shadow-authority leakage where downstream mathematical realizations R(S(n)) inject unforced structure into Genesis | draft | established | executable | `narnf.boxed_law_two` (`declared_upstream`, ref TFQ-0510) |
| `nf.epistemic.observer` | observer overreach | draft | proposed | absent | key absent |
| `nf.epistemic.odnf` | frame-free global sameness claims | draft | proposed | absent | empty list |
| `nf.epistemic.onf` | agent laundering | draft | proposed | absent | empty list |
| `nf.epistemic.pvnf` | authority hallucination | draft | proposed | absent | empty list |
| `nf.epistemic.replica` | false sameness | draft | proposed | absent | empty list |
| `nf.epistemic.snnf` | unlocatable survivability | draft | proposed | absent | empty list |
| `nf.epistemic.state` | scalar state fiction | draft | proposed | absent | empty list |

`theory_status: established` on `nf.coda.eqnf`, `nf.epistemic.efnf`, and `nf.epistemic.nar_nf` is the identity declaration. It does not close an atlas row. The two declared obligations stay `OPEN`. `nf.epistemic.efnf` has no obligation entry to open.

### Declared obligations

`obl.eqnf.claim_hygiene_invariant` copies the `nf.coda.eqnf` entry and stays `OPEN`. `obl.narnf.boxed_law_two` copies the `nf.epistemic.nar_nf` entry and stays `OPEN`. Neither row says the upstream note was checked. `certified_implies_authorized` remains false on both contracts (`authorized_by` null).

### No declared proof obligation

These thirteen contracts have an empty `proof_obligations` list or no such key. No obligation id was invented for them.

Empty list: `nf.epistemic.authority`, `nf.epistemic.cnf`, `nf.epistemic.enf`, `nf.epistemic.freshness`, `nf.epistemic.location`, `nf.epistemic.odnf`, `nf.epistemic.onf`, `nf.epistemic.pvnf`, `nf.epistemic.replica`, `nf.epistemic.snnf`, `nf.epistemic.state`.

Key absent: `nf.epistemic.efnf`, `nf.epistemic.observer`.

### Hygiene wall

`wiki/Observer-Relative-Ontology.md` states AuthorityEffect None and `certified_implies_authorized: false`, and says Authority Normal Form and the terminal partition enforce that pair on every contract evaluation. `nf.epistemic.authority` lists the non-claim that certified does not imply authorized. Every contract in the register above sets `authorized_by: null` and `certified_implies_authorized: false`. That wall is `src.observation.certified_does_not_authorize`, status `PROSE_ONLY`. It is not a dependency of any other row.

### Source disagreements that are not obligations

`wiki/Observer-Relative-Ontology.md` describes `nf.coda.eqnf` as an observation-map kernel with terminal `KernelViolationRefusal`. The contract excludes claim-hygiene failures and routes to Accept, WeakenClaim, StripHypeVerbs, RetainTie, and Refuse. This paper's section 1 already calls EQNF the four-point hygiene quad. `README.md` names epistemic quotient kernels for EQNF. `normal_forms/nf.coda.eqnf.md` has a separate Epistemic Claim Quadrant about factor uniqueness, and its embedded YAML is not byte-identical to `normal_forms/nf.coda.eqnf.yaml`: universal versus canonical, proving versus supporting, and a rewritten hype-verb list. The embedded obligation id, status, ref, and section still match the contract. The disagreement is `src.observation.eqnf_sources_disagree`. It does not replace `obl.eqnf.claim_hygiene_invariant`.

The same guide states a freshness monotonicity law and the label AuthorizedFresh. `nf.epistemic.freshness` declares Fresh, Stale, LagExceeded, Invalidate, and Refuse, and its obligation list is empty. Section 4 of this paper already says the narrow claim does not cover a theorem that observer posets are monotone in every implementation. That disagreement is `src.observation.freshness_poset_not_declared`. AuthorizedFresh is not read as authorization.

Two further treatise drifts are recorded here and are not nodes. `normal_forms/nf.epistemic.efnf.md` rewrites the invariant word guarantees to "ensures under declared assumptions"; the contract file keeps guarantees, and no proof obligation is declared. `normal_forms/nf.epistemic.authority.md` sections 2 through 5 describe freshness bounds and the labels AuthorityValid, StaleReadRefused, UnauthorisedCertificate, and AuthorityLaundering, and they name test files that are not in this checkout. The contract terminals remain AvailableOnly, Valid, Certified, Authorized, Actionable, AuthorityLaundering, and Refuse, with `verification_status: absent` and an empty obligation list. The non-claim that certified does not imply authorized does not conflict with the wall.

`nf.ddc.terminal_partition`, `nf.security.efnf`, and `nf.recursion.asrf` stay in section 1 of this paper. This addendum does not add obligations for them.

SHA-256 pins for the files cited by these rows are the `source_anchors` in `dag/derivations/corpus/03-observation/nodes.json`.

## Evidence, refusal, and DDC obligations entered

AuthorityEffect: None. `certified_implies_authorized: false`.

This addendum is for `atlas/archive/04-observation-authority-and-refusal.md`. It records the 04-evidence intake. It does not discharge any obligation. A loss-ledger sentence or a refusal sentence is not a proof dependency. Atlas status stays OPEN where a contract declares an obligation, including when `verification_status` is `executable`. `normal_forms/nf.evidence.cdc.yaml` is not in this slice.

Public pin for the wiki pages: https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki. The contract bytes are the local `normal_forms/` files.

### Obligations entered

Three declared `proof_obligations` entries are nodes. None is proved here.

- `obl.efnf.permission_soundness_precondition`. Contract `nf.security.efnf`. Declared status `open_proof_obligation`. The YAML `statement` was added at v0.8.6 (`NF-49`). The note asks for independent verification that `pi_U` implements the declared authorization policy. `theory_status` proposed, `contract_status` draft, `identity.status` draft, `verification_status` executable. Section is absent.
- `obl.efnf.typed_commutation_square`. Contract `nf.security.efnf`. Declared status `theorem_shaped`. Statement: `pi_{U, t+1} o Delta_t = Delta_{U, t} o pi_{U, t}` holds on all valid transitions under verified sound projections. Same identity statuses. Section is absent. Executable verification does not close the row.
- `obl.sql_totality.semantic_nf4_nf5_nf6`. Contract `nf.operational.schema-totality`. Declared status `open`. Statement: declare complete semantic domains, MVDs, and JDs before stronger normalization certification. `identity.status` is active. The keys `theory_status`, `contract_status`, and `verification_status` are absent. They are not filled from the wiki table.

### Contracts with empty or missing proof_obligations

No node was invented for these. `proof_obligations` is either `[]` or the key is missing.

- `nf.ddc.context_boundary`. Excludes anomaly: scope laundering and unmonitored carrier expansion where boundary dependencies are disguised as resolved defects. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing.
- `nf.ddc.dual_witness`. Excludes anomaly: primal-only defect claims without dual circulation certificates, or unprincipled tie-breaking overriding primary defect worsening. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing.
- `nf.ddc.hodge_canonical`. Excludes anomaly: unseparated cochain defects where exact coboundary tension and irreducible harmonic cycle circulation are entangled without orthogonal decomposition. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The wiki failure-mode wording disagreement is `src.evidence.hodge_failure_wording`, not an obligation.
- `nf.ddc.lift_ledger`. Excludes anomaly: unlicensed dimension expansions, broken step adjacency in multi-step descent/lift chains, or unresolved empty ledgers. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The treatise reconstruction disagreement is `src.evidence.lnlf_treatise_reconstruction`.
- `nf.ddc.loss_ledger`. Excludes anomaly: silent dimension truncation and unwitnessed degree-of-freedom loss during representation coarsening. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The treatise reconstruction disagreement is `src.evidence.llnf_treatise_reconstruction`. This id is not `nf.evidence.loss_ledger`.
- `nf.ddc.refusal_receipt`. Excludes anomaly: untyped failure states, unhandled execution crashes, state-mutating refusals, or unconstrained retry loops. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing.
- `nf.ddc.terminal_partition`. Excludes anomaly: post-terminal mutation, continuation past halting criteria, or conflating routing terminal verdicts with sovereign authority. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The treatise axis disagreement is `src.evidence.tpnf_treatise_axes`. Terminal partition is not a grant of authority.
- `nf.ddc.trace_merkle`. Excludes anomaly: non-reproducible, un-receipted, out-of-order, or mutated execution steps committed to trace. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The non-claim wording disagreement is `src.evidence.trace_merkle_nonclaim`.
- `nf.evidence.certificate`. Excludes anomaly: uncertified representation transport. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` empty.
- `nf.evidence.ddanf`. Excludes anomaly: a trace that cannot be replayed to the same state hashes and the same defect vectors. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` missing.
- `nf.evidence.loss_ledger`. Excludes anomaly: unledgered erasure. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` empty.
- `nf.evidence.provenance`. Excludes anomaly: unprovenanced tuple derivation. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` empty. The non-claim wording disagreement is `src.evidence.provenance_nonclaim`.

`nf.security.efnf` and `nf.operational.schema-totality` are not in this list. Each has at least one `proof_obligations` entry, entered above. Their extra wording disagreements are `src.evidence.efnf_leak_nonclaim` and `src.evidence.schema_totality_status`.
