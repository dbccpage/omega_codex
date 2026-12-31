# Architecture Decision Record Proposal: Canonical Subsystem and Type Ownership Baseline Post-PR #82

| Field | Value |
| --- | --- |
| Status | Proposed (Non-Active / Informational in PR 1) |
| Date | 2026-08-15 |
| Base Commit | `863ded333ec7b23d55cda4745472d2e8c60b5222` |
| Base Tree | `d508e79ff7e4913025079d4fa8c0c8e1fd709cf6` |
| PR #82 Merge | `d851665077faeeb8845e404e1d214a9a43fcc5ca` |
| AuthorityEffect | None |

---

## 1. Context and Problem Statement

The landing of PR #82 decomposed monoliths across `symbol_game` and established strongly typed, exact-equality Value Objects in `omega_engine/crates/domain/shared_kernel/`. However, the repository preserves several legacy ownership ambiguities and factual contradictions:

1. **Epoch & Cutover Ambiguity**: `.agents/README.md` asserts A00 audit containment and no active cutover, whereas `.agents/registry/compatibility-epoch.yaml` asserts A01 active cutover.
2. **Factual Contradiction on Markdown Entrypoints**: `.agents/README.md` claims `.agents/skills/` contains no Markdown entrypoints, while dozens of active `SKILL.md` entrypoints exist.
3. **Stale Council Paths**: Governance documents cite `omega_engine/anomalon_councils`, while canonical files live under `omega_engine_governance/anomalon_councils/`.
4. **Stale Residual Crate Naming**: Earlier ADR text cites `omega_engine/crates/residual_algebra`, which does not exist and represents a retired naming pattern.
5. **Uncreated WAS Package**: `omega_engine_workflows_agents_skills` is referenced in architectural plans but does not yet exist.
6. **Capability Domain Confusion**: `AgentLicense`, `HostCapability`, and `ActionLicense` risk conceptual confusion if their boundaries are not strictly separated.

---

## 2. Proposed Canonical Ownership Allocations

### 2.1 Cross-Domain Value Objects: `omega_engine/crates/domain/shared_kernel/`
`shared_kernel` is the canonical owner of genuinely cross-domain primitive Value Objects:
- Strongly typed exact-equality identifiers (`TaskId`, `CandidateId`, `PacketId`, `RunRootId`, `SessionId`, `ContentDigest`, `SchemaVersion`, `Code`).
- Resource and execution limits (`CandidateBudget`, `OperationBudget`, `ByteCount`).
- Execution kinds, turns, and dispositions (`TurnKind`, `TurnRole`, `Disposition`, `RequiredReplyFields`, `AuthorityEffect`).
- Immutable data structures (`DataRecord` with recursive `MappingProxyType` and `tuple` freezing).

### 2.2 Mathematical Operads & Composition: `omega_engine/kernel/higher_operad/`
`omega_engine/kernel/higher_operad` is the mathematical owner of:
- Operad colours (`ColourSpec`), operations (`OperationSpec`), and signatures (`BoundarySignature`).
- Terms (`Primitive`, `Substitute`, `OperationTerm`, `NormalizedTerm`).
- Operadic term composition, equivalence (`admit_equivalence`), and 2-morphism path rewrites (`Path2`).
- Operadic term admissibility (`AgentLicense`, `LicensedTerm`, `authorize_normalized_term`).
- **Rule**: `.agents/operad/` remains source metadata. Do not create an `operad_theory` package.

### 2.3 Anti-Skill Domain Types: `omega_engine/crates/prompt_civilization/domain/models.py`
`prompt_civilization` is the canonical owner of:
- `AntiSkillCandidateV1` and `AntiSkillSpecV1`.
- **Rule**: The future WAS package will reference these types via `CatalogAntiSkillRefV1` rather than redefining or cloning them.

### 2.4 OEOS Host Contracts & Deterministic Registry: `omega_engine_governance/contracts/contracts_oeos/`
- Canonical home of the 16 OEOS host contracts extending `urn:omega:constitution:base_host_contract:v1.0.0`.
- The committed `oeos_contract_registry.v1.json` (`registry_semantic_id: 508fba84405377a9664dcd6860213f059e2f23a04c2d851493126fa76a5d0dda`) binds exact contract bytes, dependency DAG, and validator source bytes with `runtime_enforcement: false` and `AuthorityEffect: None`.
- **Rule**: Retain and reuse this registry; do not rebuild it.

### 2.5 Anomalon Councils & Governance Rules: `omega_engine_governance/anomalon_councils/`
- Canonical home of council definitions, dictionary YAML files (`abbreviations.yaml`, `lexicon.yaml`, `prime_rules.yaml`, `rules.yaml`, `rosetta.yaml`).
- **Rule**: Compile council rules strictly from `omega_engine_governance/anomalon_councils/`.

### 2.6 Disjoint Capability Boundaries Rule
The system strictly enforces three non-overlapping capability domains:
1. **`AgentLicense`** (`higher_operad`): Validates algebraic composition admissibility of operations within an agent's capability slice. Does not authorize machine execution.
2. **`HostCapability`** (`contracts_oeos`): Authorizes bounded, sandboxed machine effects (CAS read/write, process spawn, network socket).
3. **`ActionLicense`** (`constitution`): Authorizes one typed Engine state transition under governance authority.

**Rule**: These three types share no base class, trait, constructor, parser, coercion, or widening conversion.

### 2.7 Residual Algebra Policy
- Pure generic mathematics remains in `homology_theory` or `higher_operad`.
- Do not create `omega_engine/crates/residual_algebra`.
- A future `residual_algebra_theory` is permitted only if an explicit mathematical ownership audit proves generic algebra is unrepresented in existing kernels.

---

## 3. Status in PR 1

In PR 1, this ADR is **PROPOSED ONLY**.
- No runtime implementations, import graphs, registry activations, or `.agents` files are modified in PR 1.
- Activation occurs sequentially through PR 2 (Admit Owners & Repair Contradictions) through PR 5 (Authority-Bound Run and Replay).
