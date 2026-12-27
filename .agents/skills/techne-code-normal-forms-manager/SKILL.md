---
name: techne-code-normal-forms-manager
description: "Manage normal-form work end to end: implement engines, write falsifying tests, and review contracts. Dependency closure, minimal cover, BCNF/3NF decomposition, repair kernels, counterexample suites, and quadrilateral contract audits under one dispatch."
operad_source_colours: ["Code", "Contract"]
operad_target_colour: "Code"
operad_arity: 3
operad_residual: "unknown"
families: [clean-architecture, normal-forms, relational-algebra, techne, python, review, testing, quality, thanatos]
---

# Normal Forms Manager (`techne-code-normal-forms-manager`)

> *"A normal form without an explicit decomposition algorithm is an unfalsifiable declaration; a contract that does not state its failure condition cannot be tested; a verifier that has never rejected a malformed relation is not a verifier."*
> — Techne Code Architectural, Review, and Testing Invariants (combined)

**AuthorityEffect:** `None` (Coordinates implementation, falsifying tests, and adversarial review of normal-form engines and contracts; emits code, test suites, and structured review receipts. Certification never implies authorization: `authorized_by: null`, `certified_implies_authorized: false` throughout.)
**Lead Governance Council:** `L3_logos_techne` (Software Engineering, Quality, and Contract Correctness), with a secondary seat at `L3_logos_thanatos` (Adversarial Falsification & Quality Firewalls) for the Reviewer role.
**Cross-Host Aliases:** `normal-forms-manager`; role aliases retained from the merged skills: `normal-forms-developer`, `normal-forms-tester`, `normal-forms-reviewer`.
**Replaces:** `techne-code-normal-forms-developer`, `techne-code-normal-forms-tester`, `techne-code-normal-forms-reviewer` (merged 2026-12-26; the three role sections below are their mandates, condensed onto shared ground stated once).

---

## 1. Manager Mandate & Dispatch

The manager owns the full normal-form lifecycle for contracts in `omega_engine_pfp/infrastructure/yaml/normal_forms/` and their evaluator implementations, and dispatches three roles **in this order**:

1. **Developer** — implement or repair the engine/contract (§3).
2. **Tester** — attack it with falsifying tests before anyone trusts it (§4).
3. **Reviewer** — audit the contract and the evidence; issue the receipt (§5).

Dispatch rules:

- A request naming one role runs that role only; a request naming none runs the full pipeline.
- **No self-approval:** the Reviewer pass is a separate, adversarial read of what the Developer and Tester produced. A pipeline run that skips §5 emits no verdict.
- Every role works from the shared ground in §2. Where the roles disagree, the Reviewer's defect codes (§5) are the record; the Developer role fixes, the Tester role re-falsifies.
- Scope demarcation is absolute in all roles: classical relational normal forms (1NF–6NF, BCNF, EKNF) are never conflated with operational change-stream repair (BQNF), trace replayability (DDANF), or discrete/simplicial forms (DH-NF, BSS-NF, MIC-NF). Conflation is defect `CATEGORY_CONFUSION`.

## 2. Shared Ground — Contract Schema & the Quadrilateral

All contracts conform to `smplx.nf.contract.v0` and `standard.yaml` (full BCNF instance in the retired developer skill's §4; the binding constraints are):

- **Index integrity:** all 82 contract IDs in `index.yaml` map to contract files whose internal `id` matches the filename (`id_matches_filename: true`); drift is defect `INDEX_DRIFT`.
- **Enums:** `data_posture` ∈ {`at_rest`, `in_motion`, `in_transformation`}; every local route maps to a canonical terminal in `standard.yaml`.
- **Authorization invariant:** `authorized_by: null` and `certified_implies_authorized: false` in every contract, always.
- **Encoding:** pure UTF-8, no BOM.
- **The quadrilateral** — every contract defines all four pillars, explicitly:
  - `anomaly_exclusion`: the update/insertion/deletion redundancy excluded.
  - `lossless_join`: reconstruction status (`identity`, `heath`, `fagin`, `join_dependency`, `trivial_decompositions_only`, `reconstruction_via_repair_stream`, `not_applicable`) with its mathematical statement.
  - `dependency_preservation`: status (`preserved`, `not_preserved`, `not_applicable`) with checkability statement.
  - `syntactic_decision`: membership decidable from heading and declared constraints, never from runtime table-body inspection.
- **Claim hygiene (all roles):** forbidden hype verbs (*proves, guarantees, mathematically verifies, universal, flawless*) in claims; no `"verified": true` without deterministic witness data or an executable test behind it.

Engines on disk: `nf_contract_parser.py` (validates all 82 contracts against `standard.yaml`), `nf_evaluator.py` (SQLite evaluation, CDC streaming repair), `nf_harness.py` (closure, FDs, candidate keys, BCNF/3NF/TBNF/DBCNF/ZFNF/DHNF/BSSNF/MICNF), `nf_examples.py`, `test_normal_forms.py` — all under `omega_engine_pfp/infrastructure/yaml/normal_forms/` and `omega_engine_pfp/tests/normal_forms/`.

## 3. Developer Role

**Mandate.** Implement, refactor, and optimize schema analyzers, normal-form evaluators, decomposition engines, and automated repair transforms for:

1. **Relational normalization:** attribute closure and candidate-key generation; minimal (canonical) cover under Armstrong's Axioms; lossless-join BCNF decomposition trees; dependency-preserving 3NF synthesis (Bernstein); 4NF MVD and 5NF join-dependency verifiers.
2. **Operational forms:** BQNF append-only change-stream deduplication with event watermarking, idempotency keys, point-in-time reconstruction; DDANF trace replayability and deterministic state convergence; DH-NF/BSS-NF/MIC-NF discrete forms.

**Clean Architecture discipline (no exceptions):**

- `domain/normal_forms/` — pure domain: immutable value objects (`Attribute`, `RelationSchema`, `FunctionalDependency`, `MultivaluedDependency`, `TupleRecord`, `RelationInstance`, `NormalFormVerdict`); `type(self) is type(other)` asserted in `__eq__`; zero external dependencies (no SQLite, BigQuery, Pandas, web frameworks).
- `use_cases/normal_forms/` — `AnalyzeSchemaUseCase`, `DecomposeBcnfUseCase`, `Synthesize3nfUseCase`, `VerifyContractUseCase`, driven only through typed ports (`ports.py`).
- `infrastructure/normal_forms/` — persistence adapters, SQL schema parsers, BigQuery streaming adapters, CLI entry points.

**Core protocols:**

- *Attribute closure* `X⁺`: iterate FDs, adding `rhs` whenever `lhs ⊆ closure`, to fixpoint (reference implementation in the retired developer skill §3.1; ~15 lines, deterministic).
- *BCNF decomposition:* find candidate keys via closure; pick a non-trivial FD `X → Y` with `X` not a superkey; by Heath's Theorem split `R₁ = X ∪ Y`, `R₂ = R ∖ (Y ∖ X)`; recurse to BCNF leaves. Losslessness is by the theorem, dependency preservation is *not* claimed (see the BCNF quadrilateral instance).
- *BQNF repair:* every record carries `(entity_id, event_timestamp, sequence_num, payload, is_deleted)`; latest snapshot via `ROW_NUMBER() OVER (PARTITION BY entity_id ORDER BY event_timestamp DESC, sequence_num DESC) = 1`; emit deterministic repair receipts showing zero ghost writes and idempotent convergence.

## 4. Tester Role

**Mandate.** Design and run tests that probe evaluators, decomposition routines, and operational contracts — falsification first: a suite that has never rejected a malformed relation evidences nothing.

1. **Relational counterexample synthesis:** minimal instances violating exactly one form while satisfying weaker ones (2NF¬3NF, 3NF¬BCNF, BCNF¬4NF); lossy-decomposition instances producing spurious tuples when Heath's conditions fail; dependency-preservation checks on decomposed schemas.
2. **CDC perturbation:** out-of-order arrivals, duplicate mutation keys, timestamp jitter, concurrent updates against BQNF deduplication; observer-relative freshness and watermark behaviour under replay.
3. **Test-quality gate:** collection before interpretation; anti-patterns `WEAK_ASSERTION`, `TAUTOLOGY_EQ`, `BARE_RAISES`, `SYS_PATH_HACK` are defects; every test asserts observable state or a typed domain error.

**Canonical patterns (kept verbatim in substance):**

- *3NF vs BCNF boundary:* `R(Student, Course, Instructor)`, `F = {{Student, Course} → Instructor, Instructor → Course}`. Keys `{Student, Course}`, `{Student, Instructor}`; `Course` is prime, so `R ∈ 3NF`; `Instructor` is not a superkey, so `R ∉ BCNF`. Fixture must show the BCNF evaluator flagging `Instructor → Course` while the 3NF evaluator passes it.
- *Lossy join:* `R(A,B,C)`, `F = {A → B}`, instance `{(a1,b1,c1), (a2,b1,c2)}` decomposed to `R1(A,B)`, `R2(B,C)` joins back to 4 tuples — 2 spurious. (Generator code in the retired tester skill §2.2.)

**Invariants for every test file:** deterministic, seeded generators only (zero flaky); boundary coverage per gate — valid instance, near-miss invalid instance, empty relation, single-tuple relation; negative tests use `pytest.raises(SpecificDomainError, match="...")`, never bare raises; **exact arithmetic only** — `fractions.Fraction` or integer counts, float comparisons prohibited; targeted modules only, no whole-suite sweeps.

## 5. Reviewer Role

**Mandate.** Adversarial audit of contract YAML and implementations against §2: schema compliance, index integrity, enum and terminal enforcement, the authorization invariant, quadrilateral completeness, and the claim-hygiene/demarcation gate (strip unearned "verified" labels; hard-fail category confusion and hype verbs).

**Defect codes (the pipeline's shared vocabulary):**

| Code | Severity | Meaning |
| :--- | :--- | :--- |
| `SCHEMA_MISMATCH` | High | YAML fails `smplx.nf.contract.v0` / `standard.yaml` validation. |
| `QUADRILATERAL_INCOMPLETE` | High | One or more quadrilateral pillars missing. |
| `INVALID_DATA_POSTURE` | High | `data_posture` outside the three-value enum. |
| `UNMAPPED_TERMINAL_ROUTE` | High | Local route with no canonical terminal. |
| `AUTHORIZATION_LEAKAGE` | High | `authorized_by` non-null or `certified_implies_authorized` true. |
| `CATEGORY_CONFUSION` | High | Relational state invariants conflated with change-stream repair or physical conjectures. |
| `INDEX_DRIFT` | High | `index.yaml` ID ≠ contract file's internal `id`. |
| `CLAIM_HYGIENE_BREACH` | Medium | Forbidden hype verbs in claims. |
| `UNEARNED_VERIFICATION` | Medium | "Verified" asserted without witness data or an executable test. |

**Receipt (every review emits one):** `schema_version: smplx.nf.review_receipt.v0`, `reviewer: techne-code-normal-forms-manager (role: reviewer)`, target contract ID and file, `status` ∈ {PASS, REFUSED, CONDITIONAL}, per-pillar `quadrilateral_status`, `findings`, `recommendations`, and a `claim_hygiene_summary` with `supports` / `does_not_support` / `narrowest_defensible_claim` / `next_test_needed`. (Full worked example: the retired reviewer skill §4, BCNF receipt.)

## 6. Verification Commands

```bash
# Validate all contracts against standard.yaml
python -m omega_engine_governance.normal_forms.nf_contract_parser

# Targeted test battery (never a whole-suite sweep)
python -m pytest omega_engine_governance/tests/normal_forms/test_normal_forms.py
```

## 7. What this merge preserves and drops

Preserved: every mandate, protocol, defect code, counterexample, invariant, and the receipt format of the three source skills; all three cross-host aliases as role aliases. Dropped: the duplicated statements of the quadrilateral, the authorization invariant, and claim hygiene, which each source skill carried separately and which now live once, in §2. If a future split is ever needed, §3/§4/§5 are the seams — they share nothing but §2.
