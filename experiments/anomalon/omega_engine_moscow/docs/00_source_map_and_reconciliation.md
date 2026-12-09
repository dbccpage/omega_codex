# PFP Operads v0.0: Source Map and Reconciliation

**AuthorityEffect:** None.  
**Scope:** Read-only provenance reconciliation for `experiments/pfp/operads/` (v0.0).  
**Terms (`holds_on`):** Pinned read-only Git revisions below; no legacy repository was modified or bulk-copied; nothing in `experiments/pfp/operads/` is promoted to `dag/derivation_dag.json` in v0.0.

---

## 1. Pinned Authoritative Sources

Every symbol, colour name, enum, and defect entry reconstructed in `experiments/pfp/operads/` traces back to three pinned read-only sources:

| Source | Repository / Path | Pinned Revision / Snapshot | Observed Size | Role in v0.0 |
|---|---|---|---|---|
| **PFP Operads** | `proposal_fidelity_protocol_pfp` (`operads/`) | `7f3eb7d14e7a02b032844f34680acd3e8ba2655a` | 23 top-level entries (22 dirs + `__init__.py`), 2,113 files | Primary Python operad, canon JSON, resolver oracle, type registry, StructureBench reference |
| **Anomalon Operads (Python)** | `anomalon` (`omega_engine_operads/`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | 24 top-level entries (22 dirs + `__init__.py` + `ffi.py`), 4,079 files | Expanded Python package (`domain/pfp_operad/`, `ffi.py`, `data/`, split `domain/operad/` files) |
| **Anomalon Operads (Rust)** | `anomalon` (`omega_engine/crates_rs/{omega_operad_canon,omega_operad_theory,omega_operads,pfp_operads}`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | 4 Rust crates (9 + 37 + 15 + 171 files) | Canonical Rust vocabularies, planar `Term::Leaf/Node` law battery, native resolver runtime |
| **Omega Codex 008_oeop Docs** | Local [`education/9_omega_engine_documentation/008_oeop/`](../../../../education/9_omega_engine_documentation/008_oeop/README.md) | Checked-in snapshot (`00_current_source_map.md` review date 2026-11-16) | Atlas chapters 00–29, Levels 00–10, `lean4/WasOperads.lean` | Historical audit ledger, reproduced defect catalogue (`atlas/12`), polarized spec (`atlas/13`), resolver & inventory specs (`atlas/26`–`27`) |

---

## 2. Side-by-Side Top-Level Directory Reconciliation

Comparing `proposal_fidelity_protocol_pfp@7f3eb7d1:operads/` (23 top-level entries) and `anomalon@98fca6ef:omega_engine_operads/` (24 top-level entries):

| Entry | `pfp@7f3eb7d1:operads/` | `anomalon@98fca6ef:omega_engine_operads/` | Corresponding Anomalon Rust Crate(s) | v0.0 Disposition |
|---|:---:|:---:|---|---|
| `__init__.py` | Present | Present | — | Reconstructed cleanly as `code/pfp_operads/__init__.py` |
| `application/` | Present | Present | `omega_operads` | Core resolver & confinement orchestration unified in `code/pfp_operads/` |
| `canon/` | Present (`operad_canon.json`, `_generated.py`) | Absent (lives in Rust crate) | `omega_operad_canon` | Reconciled into canonical `C_10` & enum spec (`docs/01_architecture_v0.md`) |
| `catalog/` | Present | Present | `omega_operad_theory` | Deferred to v1.0RC (full skill catalog compilation) |
| `contracts/` | Present | Present | `omega_operad_canon` | Core JSON/schema contract unified in `docs/01_architecture_v0.md` |
| `controllers/` | Present | Present | — | Minimal CLI in `code/pfp_operads/cli.py`; HTTP API deferred to v1.0RC |
| `data/` | Absent | Present | — | Deferred to v1.0RC |
| `documentation/` | Present | Present | — | Replaced by `docs/` + `paper.md` + `paper_claim_ledger.md` |
| `domain/` | Present (`domain/operad/`, `domain/anti_skills/`, `planar_substitution.py`) | Present (split `domain/operad/*` + `domain/pfp_operad/` + `free_multicategory.py`) | `omega_operad_theory`, `pfp_operads` | **Reconstructed in v0.0** across Lean 4.33.0, Python, and standalone Rust |
| `ffi.py` | Absent | Present | `omega_operads` | Deferred to v1.0RC (v0.0 uses cross-language `parity_vectors.json`) |
| `frontend/` | Present | Present | — | Deferred to v1.0RC |
| `governance/` | Present | Present | — | Non-authority receipt & Treg boundaries in v0.0; councils deferred to `institutions/` |
| `hooks/` | Present | Present | — | Deferred to v1.0RC |
| `infrastructure/` | Present | Present | — | Zero external deps in v0.0; SQLite/outbox/adapters deferred to v1.0RC |
| `manifests/` | Present | Present | — | Deferred to v1.0RC |
| `migration/` | Present | Present | — | Deferred to v1.0RC |
| `patterns/` | Present | Present | — | Deferred to v1.0RC |
| `receipts/` | Present | Present | `omega_operads`, `pfp_operads` | **Reconstructed in v0.0** (`DeliberationReceipt`, canonical JSON + SHA-256) |
| `registry/` | Present | Present | `omega_operad_canon` | Minimal JSON/YAML inventory loader & drift checker in v0.0 |
| `rules/` | Present | Present | — | Deferred to v1.0RC (rules-as-code registry cutover) |
| `skill_operad/` | Present (`domain/`, `resolver/`, `skill_compiler/`, `yaml/`, `json/`) | Present | `omega_operads`, `pfp_operads` | Core planar composition, resolver, op inventory, and Treg unified in v0.0 |
| `skills/` | Present | Present | — | Deferred to v1.0RC (232+ skill catalog & 4-host mirror parity) |
| `structurebench/` | Present (11 C1–C3 constraints, 4-valued outcomes) | Present | — | Interface documented in v0.0; full evaluator port deferred to v1.0RC |
| `tests/` | Present | Present | Crate `tests/` | **Reconstructed in v0.0** (falsifying Python unittest + standalone Rust + parity vectors) |
| `workflows/` | Present | Present | `omega_operads` (`workflow.rs`) | Deferred to sibling pillar [`../../workflows/README.md`](../../workflows/README.md) & v1.0RC |

**Exact symmetric difference at top level:**
- Present only in `pfp@7f3eb7d1:operads/`: `canon/`.
- Present only in `anomalon@98fca6ef:omega_engine_operads/`: `data/` and `ffi.py`.
- The canon vocabulary JSON (`operad_canon.json` vs `omega_operad_canon`) has identical semantic entries between PFP and Anomalon, differing only in its `generated_by` provenance stamp.

---

## 3. Unification of the Legacy "Eight Operad Implementations"

The `008_oeop` audit ([`README.md`](../../../../education/9_omega_engine_documentation/008_oeop/README.md)) and source inspection identified eight overlapping legacy operad implementations across Python, Rust, and Lean:

1. `domain/operad/` aggregate (`colours.py`, `operation.py`, `operad.py`, `planar.py`, `treg.py`, `evidence.py`).
2. `domain/planar_substitution.py` standalone planar substitution helper.
3. `domain/entities/*_v3.py` OEWAS v3 entity records.
4. `domain/ddc_execution/` meta-operad execution trace models.
5. `skill_operad/domain/planar.py` (`ColoredOp`, `Term`, resolver tree kernel).
6. `skill_operad/coloured_operad.py`, `colored_operad.py` facade, and `quotient_operad.py` / `symmetric_quotient.py`.
7. `anomalon:domain/pfp_operad/` (`PolarizedOperadTriad`, `PlanarGraft`) + `free_multicategory.py` / `residual_multicategory.py`.
8. The four-crate Rust split (`omega_operad_canon`, `omega_operad_theory`, `omega_operads`, `pfp_operads`) alongside the 111-line sketch [`education/9_omega_engine_documentation/008_oeop/lean4/WasOperads.lean`](../../../../education/9_omega_engine_documentation/008_oeop/lean4/WasOperads.lean).

**v0.0 unification choice:** Rather than porting eight diverging models, v0.0 builds **one canonical coloured planar polarized operad kernel**—modeled cleanly on `pfp_operads`'s inductive `Term::Leaf/Node` grafting and law battery, `omega_operad_canon`'s closed `C_10` vocabulary, `omega_operads`'s deterministic shortest-tree resolver, and `domain/operad/treg.py`'s exact rational Treg supervisor—and realizes that single specification in three checked implementations:
- Core-only Lean 4.33.0 (`../lean4/`),
- Zero-float stdlib Python 3.12 (`../code/pfp_operads/` + `../code/tests/`),
- Zero-dependency standalone Rust (`../code/rust/`).

---

## 4. Colour Universe Reconciliation (`C_10`)

Direct inspection of `omega_operad_canon::OperadColour::NAMES`, `operad_canon.json`, `ADMITTED_FINITE_COLOURS`, and [`008_oeop/atlas/03_colours_operations_and_composition.md`](../../../../education/9_omega_engine_documentation/008_oeop/atlas/03_colours_operations_and_composition.md) settles the closed ten-colour universe `C_10` (sorted alphabetically):

```text
Audit, Code, Contract, Diagram, Ledger, Paper, Post, Proof, Receipt, State
```

Reconciled discrepancies:
- **Rejected placeholders:** Tentative names `Spec` and `Claim` are **not** part of `C_10` and are excluded from Lean, Python, Rust, and v0.0 schemas.
- **Rejected open carrier:** `omega_operad_theory::OperadColour` previously accepted arbitrary non-empty strings, and `WasOperads.lean` used a 5-colour+`custom String` sketch (`code`, `testReceipt`, `normalForm`, `leanProof`, `deliberation`, `custom`). Both are replaced by the closed 10-variant `Colour` inductive/enum.
- **Legacy alias:** `Witness` maps to `Audit` in legacy canon records; v0.0 accepts only canonical `C_10` variants.
- **Settled subcolours (8):** `Audit.hype_hits`, `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.layout_findings`, `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`.
- **Distinct families kept separate:** `prompt_colour` (7 variants) and `task_value_colour` (`Integer`, `IntegerList`) are not merged into `C_10`.

---

## 5. Reconstructed in v0.0 vs. Deferred to v1.0RC

| Capability Area | Reconstructed in v0.0 | Deferred to v1.0RC (or Sibling Pillar) |
|---|---|---|
| **Closed `C_10` & typed `OperadOp`** | Closed 10-colour enum, explicit `is_identity`, `Polarity`, 4-value `ResidualEffect`, `SwarmWing`, `Terms` | Full 5-axis lifecycle facets (`Declaration`, `SchemaBinding`, `ExecutorBinding`, `Validation`, `Terms`) & subcolour refinement |
| **Planar trees & operad laws** | Inductive `PlanarTree` (`Leaf`/`Node`), checked `compose_at`/`graftAt`, unit laws, sequential & parallel associativity (Lean proofs + Python/Rust value evaluators) | Symmetric operad action / equivariance (explicit `NONCLAIM` in v0.0); higher-operad adapters |
| **Polarized `(O^+, O^-)` & anti-ops** | Binary `Plus`/`Minus` core, fail-closed anti-op gating, refusal monotonicity, exact rational somatic decay | `CORRECTIVE` (`O_repair`) & `GATE` (`A_gate`) full pipelines; full EIS immune pharmacy (`../../eis/README.md`) |
| **Deterministic `OpResolver`** | Shortest-tree planar composition, identity support, ordered leaf values, canonical JSON tie-breaking, typed refusals | Host executor registry (`CORE_SYMBOL_GAME_HOST`), `PfpTurnExecutor` live dispatch, bounded 5-skill host adapters |
| **Capability confinement** | `SwarmWing` (4 wings) + `AgentSlice` least-privilege closure across composed trees | Full actor catalog & persona licensing (`../../actors/README.md`) |
| **Residual contractivity & Treg** | Zero-float exact rational `DeltaPhi <= 0` (3-run window) and `TregSupervisor` (`tau = 2/5`, `N >= 3`, strict `>`, independent checker, `PROTECTED_GATE`) | Live DDC tape storage & multi-run trajectory databases (`../../workflows/README.md`) |
| **Receipts & parity** | `DeliberationReceipt` (`AuthorityEffect: "None"`), canonical sorted JSON + SHA-256, cross-language `parity_vectors.json` | Append-only Merkle log storage, HMAC/DSSE cross-party signing, SQLite-WAL transactional outbox |
| **Estate & bench surfaces** | Minimal JSON/YAML inventory & drift checker (`SETTLED` vs `PROPOSED`) | 232-skill catalog compilation, 4-host mirror parity (`.agents`, `.claude`, `.codex`, `.grok`), `structurebench` 11-constraint suite, `ffi.py` |

---

## 6. Legacy Defects Addressed from Day One

The following reproduced defects from [`008_oeop/atlas/12_open_issues_nonclaims_and_roadmap.md`](../../../../education/9_omega_engine_documentation/008_oeop/atlas/12_open_issues_nonclaims_and_roadmap.md) and direct code inspection are explicitly addressed by v0.0:

1. **Open colour carrier drift** -> Closed 10-variant `Colour` enum in Lean, Python, and Rust.
2. **Vacuous associativity and unit checks** (`composition_matrix.json` empty `associativity_laws`; `coloured_operad.py` writing/reading back its own unit entries) -> Structural inductive proofs of left/right unit and sequential/parallel associativity on `PlanarTree` in Lean 4.33.0, paired with multi-arity value-evaluator tests in Python and Rust.
3. **Identity spoofing by `id_*` prefix** -> Structural `is_identity` tag / `Identity` constructor checked against `inputs == [c]`, `output == c`, and identity evaluation behavior.
4. **Composite ID collisions (`f"{o}_o{slot}_{i}"`)** -> Canonical structural tree serialization and SHA-256 content addressing.
5. **Double residual addition & 1-tuple argument unpacking** (`skill_operad/domain/planar.py`) -> Accumulate node residual once; treat each slot payload as an atomic value.
6. **Floating-point leaks** (`antibodies.py` `risk_score`, `receipt_to_residual`) -> Zero floats enforced by AST check in Python, type-level exclusion (`f32`/`f64` banned) in Rust, and `Nat`/`Int` cleared denominators in Lean.
7. **Unchecked executor exceptions, unvalidated `anti.slot`, & duplicate-colour dict collapse** -> Preflight guard-slot validation, typed refusals on all errors, and ordered leaf value sequences for repeated colours.
8. **Symmetric-closure factorial blowup & non-group `permute`** -> Strictly planar v0.0; symmetric action remains an explicit `NONCLAIM`.
9. **Incomplete receipt digests & mutable `authority_effect`** -> Constructor-enforced `authority_effect == "None"` and deterministic SHA-256 over all bound fields.
10. **Dead facades & synthetic boilerplate** (`BoundaryRecord*`, broken `quotient_operad.py` bare imports) -> Single unified v0.0 kernel with zero external dependencies in Python and Rust.

---

## 7. Legacy Claims vs. New Terms-Disciplined Claims

| Topic | Legacy Phrasing (Retired in v0.0) | Terms-Disciplined v0.0 Claim |
|---|---|---|
| **Governing preconditions** | "admission", "admitted operation", "admitted colour" | **Terms** (`Terms`, `holds_on`, `supplies_terms`): a result holds only on the declared terms agreed between parties. (Legacy enum strings such as `AdmissionFacet` are cited only as historical source names.) |
| **Authority boundary** | Occasional production-executor labels in older chapters (e.g., `atlas/20`) | **`AuthorityEffect: None`** across every doc, kernel type, and receipt. Passing checks are evidence on declared terms, never operational authorization. |
| **Operad laws** | "Verifies operadic associativity" (when checking colour lists only) | Lean 4.33.0 checks structural unit, sequential, and parallel associativity on `PlanarTree` grafting; Python and Rust check concrete multi-arity evaluators on finite fixtures. Behavioral equivalence across arbitrary host executors remains a `NONCLAIM`. |
| **Contractivity** | Uncertified `residual_effect: contractive` in skill frontmatter | Defaults to `unknown`. `CONTRACTIVE_OBSERVED` applies only after `>= 3` consecutive exact rational observations with `DeltaPhi <= 0` on declared fixtures; it does not support claims beyond tested fixtures. |
| **Symmetry & persistence** | Informal references to symmetric operads, RFC 8785, or lossless SQLite | Strictly planar non-symmetric coloured operad; canonical sorted compact JSON profile (explicitly named, without overclaiming full RFC 8785 float canonicalization since floats are excluded); persistence deferred to v1.0RC. |

---

## 8. Claim Discipline Summary

1. **What this document supports:** Exact revision-pinned provenance between `proposal_fidelity_protocol_pfp@7f3eb7d1`, `anomalon@98fca6ef`, `008_oeop`, and the v0.0 `experiments/pfp/operads/` reconstruction scope.
2. **What it does not support:** Runtime test outcomes, formal Lean proof counts, or promotion into `dag/derivation_dag.json`.
3. **Narrowest defensible claim:** Records the reconciled source inventory, settled `C_10` colour set, legacy defect list, and v0.0 vs. v1.0RC boundary on the cited Git commits.
4. **Next check needed:** Cross-check every symbol and schema field in [`01_architecture_v0.md`](01_architecture_v0.md) against the Lean, Python, and Rust implementations and independent verifier output.
