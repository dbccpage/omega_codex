# Normative System Architecture: WAS, Higher Operad, Governance & OEOS Boundaries

| Field | Value |
| --- | --- |
| Status | Canonical Normative Specification |
| Version | 2.0.0 (Post-PR #82 / Epoch 1) |
| AuthorityEffect | None |
| Controlling Baseline | `final_omega_engine_system_architecture_20260812.md` |

---

## 1. System Invariants & Disjoint Capability Law

1. **Shared Kernel Exclusivity**: `omega_engine/crates/domain/shared_kernel/` is the sole canonical owner of cross-domain primitive Value Objects (exact-type equality, strict validation, deterministic hashing, immutable records).
2. **Mathematical Operad Ownership**: `omega_engine/kernel/higher_operad/` is the dependency-free mathematical owner of colours, operations, terms, composition, and admissibility. `.agents/operad/` is source metadata.
3. **Anti-Skill Ownership**: `omega_engine/crates/prompt_civilization/domain/models.py` owns `AntiSkillCandidateV1` and `AntiSkillSpecV1`. WAS references them via `CatalogAntiSkillRefV1`.
4. **OEOS Host Boundary**: OEOS owns machine effects (CAS, process, socket, quota) and host capabilities. It does not own mathematics, evaluators, terminal verdicts, `ActionLicense` tokens, or Engine transitions.
5. **Disjoint Capability Principle**:
   - **`AgentLicense`**: Proves operadic admissibility of a term within an agent's capability slice.
   - **`HostCapability`**: Permits a bounded, sandboxed machine operation.
   - **`ActionLicense`**: Authorizes a single typed Engine transition.
   - *These three types share no base class, parser, constructor, or widening conversion.*

---

## 2. Normative Architecture Graph

```mermaid
flowchart TD
    subgraph EstateMetadata["Legacy-Current Source (.agents/)"]
        AgentSpecs["Agent Functors<br/>(.agents/agents/)"]
        SkillSpecs["1-Morphism Skills<br/>(.agents/skills/)"]
        MetaSkillSpecs["Meta-Skills<br/>(Higher-Arity Quotients)"]
        Families["Skill Families<br/>(lib-, goo-, meta-, techne-)"]
        WorkflowSpecs["2-Morphism Workflows<br/>(.agents/workflows/)"]
    end

    subgraph PromptCiv["Prompt Civilization Domain"]
        AntiSkills["AntiSkill Candidates & Specs<br/>(AntiSkillCandidateV1 / SpecV1)"]
    end

    subgraph SharedKernel["Shared Kernel Domain (shared_kernel/)"]
        VOs["Value Objects<br/>(Id, Budget, Kind, Digest, DataRecord)"]
        AuthorityNone["AuthorityEffect.NONE<br/>('None')"]
    end

    subgraph MathKernel["Higher Operad Kernel (higher_operad/)"]
        Colours["Colours & Operations<br/>(ColourSpec, OperationSpec)"]
        Terms["Operadic Terms & Normalization<br/>(Primitive, OperationTerm, NormalizedTerm)"]
        Composition["Operadic Composition & Equivalence<br/>(Path2, admit_equivalence)"]
        AgentLic["AgentLicense<br/>(Composition Admissibility Witness)"]
    end

    subgraph WAS["Workflows, Agents & Skills (WAS Catalog)"]
        WASCatalog["Shadow Catalog Snapshot<br/>(EstateCatalogSnapshotV1)"]
        LicensedTerm["LicensedTerm<br/>(Term + AgentLicense)"]
        ExecPlan["ProposedExecutionPlan<br/>(Deterministic Task DAG)"]
    end

    subgraph Governance["Governance & Engine Core"]
        Councils["Anomalon Councils<br/>(omega_engine_governance/anomalon_councils/)"]
        PolicyEvaluator["Policy & Evaluator Gates<br/>(LocalGreen != GlobalGreen)"]
        ActionLic["ActionLicense<br/>(Typed Engine Transition Token)"]
    end

    subgraph OEOS["OEOS Host & Execution Ring"]
        HostCaps["HostCapability<br/>(Bounded Machine Effects)"]
        HostExec["HostExecutor / Adapters<br/>(CAS, Process, Sandbox, Quota)"]
        AppReceipt["ApplicationReceipt<br/>(Durable Execution Output)"]
        ReplayReceipt["Independent ReplayReceipt<br/>(Recomputed Verification)"]
    end

    %% Relationships
    AgentSpecs -->|Declares Slices| WASCatalog
    SkillSpecs -->|Declares Operations| WASCatalog
    MetaSkillSpecs -->|Quotient Ops| WASCatalog
    Families -->|Classifies| SkillSpecs
    WorkflowSpecs -->|Pipeline DAG| WASCatalog
    AntiSkills -->|CatalogAntiSkillRefV1| WASCatalog

    VOs -->|Constitutes Primitives| WASCatalog
    VOs -->|Constitutes Primitives| MathKernel
    AuthorityNone -->|Enforces Invariant| WASCatalog

    WASCatalog -->|Compiles Operations| Colours
    Colours --> Terms
    Terms --> Composition
    AgentSpecs -->|Binds Capability Slice| AgentLic
    AgentLic -->|Authorizes Composition| LicensedTerm
    Composition --> LicensedTerm

    LicensedTerm --> ExecPlan
    ExecPlan --> PolicyEvaluator
    Councils -->|Governs Policy| PolicyEvaluator
    PolicyEvaluator -->|Approved Transition| ActionLic

    ActionLic --> HostExec
    HostCaps -->|Enforces Machine Quota| HostExec
    HostExec --> AppReceipt
    AppReceipt -->|Recomputes from Bytes| ReplayReceipt
```

---

## 3. Visual Artifact Reference

The nonnormative visual rendering corresponding to this normative architecture is available at:
`omega_engine_product_planning_office/_project_anomalon_codename_woland/project_woland_docs/01_architecture/oeos/was_oeos_architecture_map.jpg`
