# PFP Operads Roadmap: v0.0 to v1.0RC (7-Day Plan)

**AuthorityEffect:** None.  
**Scope:** Concrete Day-1 to Day-7 engineering and formalization plan taking `experiments/pfp/operads/` from the v0.0 core kernel to a release-candidate v1.0RC integrated with the five sibling PFP pillars (`eis/`, `pciv/`, `actors/`, `institutions/`, `workflows/`).  
**Terms (`holds_on`):** Each day's milestone closes only when its declared executable check passes with zero floats, zero `sorry`/custom Lean axioms, and `AuthorityEffect: None`.

---

## 1. Pillar Topology under `experiments/pfp/`

```mermaid
flowchart LR
    OP["operads/<br/>(Closed C_10, Planar Trees,<br/>Polarized Core, Resolver, Receipts)"]
    EIS["eis/<br/>(Epistemic Immune System:<br/>Antibodies, Thymus, Full Treg)"]
    PCIV["pciv/<br/>(Prompt Civilization:<br/>Lineage, Fitness, Skill Evolution)"]
    ACT["actors/<br/>(Swarm Roles, Personas,<br/>AgentSlice Registry)"]
    INST["institutions/<br/>(Councils, Registers,<br/>Deliberation Norms)"]
    WF["workflows/<br/>(Bounded Execution Graphs,<br/>DDC Tapes, Replay Chains)"]

    OP -->|"Anti-op graft ports<br/>& Treg receipts"| EIS
    OP -->|"Typed op signatures<br/>& terms schemas"| PCIV
    OP -->|"AgentSlice & 4-wing<br/>confinement laws"| ACT
    OP -->|"DeliberationReceipt<br/>(AuthorityEffect: None)"| INST
    OP -->|"Checked PlanarTree plans<br/>& residual budgets"| WF
    EIS -.->|"ImmuneScreenPort<br/>(fail-closed)"| OP
    ACT -.->|"Licensed slice tables"| OP
```

| Sibling Pillar | Placeholder | Boundary Contract with `operads/` |
|---|---|---|
| **EIS** | [`../../eis/README.md`](../../eis/README.md) | `operads/` calls immune checks only through a fail-closed `ImmuneScreenPort` (no silent fallback when an immune host is absent); `eis/` owns full antibody pharmacy, thymus negative selection, and two-signal danger gates. |
| **PCiv** | [`../../pciv/README.md`](../../pciv/README.md) | `pciv/` proposes candidate skills/anti-skills and prompt mutations; candidates enter `operads/` only as untrusted `PROPOSED`/`CANDIDATE` records checked against `C_10`, arity, and dual-control fixtures. |
| **Actors** | [`../../actors/README.md`](../../actors/README.md) | `actors/` owns concrete swarm seats and persona capability manifests; `operads/` enforces `AgentSlice` confinement and orthogonal 4-wing boundaries over composed trees. |
| **Institutions** | [`../../institutions/README.md`](../../institutions/README.md) | `institutions/` consumes content-addressed `DeliberationReceipt` chains (`AuthorityEffect: None`) for council agendas, minutes, and human-sign-off packets; `operads/` never confers institutional authority. |
| **Workflows** | [`../../workflows/README.md`](../../workflows/README.md) | `workflows/` executes checked planar plans produced by `OpResolver`, records DDC alphabet traces (`E, R, C, I, Λ, D, M, T`), and persists append-only replay ledgers. |

---

## 2. Seven-Day Plan: v0.0 -> v1.0RC

### Day 1 — v0.0 Core Kernel Baseline (Current Slice)
- **Objective:** Establish the single unified coloured planar polarized operad kernel across Lean 4.33.0, zero-float Python 3.12, and zero-dep standalone Rust under `experiments/pfp/operads/`.
- **Deliverables:**
  - Folder skeleton for `experiments/pfp/` and all 5 sibling pillar placeholders.
  - Reconciled docs (`00_source_map_and_reconciliation.md`, `01_architecture_v0.md`, `02_roadmap_v0_to_v1rc.md`), `paper.md`, `paper_claim_ledger.md`, and `README.md`.
  - Standalone Lean 4.33.0 proofs of `PlanarTree` well-typedness, unit laws, sequential/parallel associativity, refusal monotonicity, slice confinement, exact integer residual contractivity, exact Treg tolerance, and `AuthorityEffect.none`.
  - Python + Rust kernels passing shared `parity_vectors.json` with identical trees, refusals, Treg verdicts, and SHA-256 digests.
- **Falsifier / Exit Check:** Standalone `lean` (zero `sorry`/custom axioms), Python `unittest` + zero-float AST scan, Rust `cargo test --offline` + zero `f32`/`f64` scan, and independent verifier sign-off.

### Day 2 — Subcolour Refinement & 5-Axis Lifecycle Facets
- **Objective:** Extend the v0.0 `C_10` core with the 8 settled subcolours (`Audit.hype_hits`, ..., `Ledger.source_hashes`) and the 5-axis lifecycle facet model (`DeclarationFacet`, `SchemaBindingFacet`, `ExecutorBindingFacet`, `ValidationFacet`, `TermsFacet`) from `omega_operad_canon`.
- **Deliverables:**
  - Strict `Base.sub` port parser & refinement checker (`OI2_PORT`, `OI5_REFINES` parity with `008_oeop/atlas/26`).
  - Lean theorems for subcolour erasure projection (`subcolour -> baseColour`) preserving `WellTyped` and planar associativity.
  - Updated `parity_vectors.json` covering subcolour refinement and coarse-to-fine leaf-order swap rejections.
- **Falsifier / Exit Check:** Swapping two distinct subcolours of the same base colour triggers `OI5_REFINES` / `COLOUR_MISMATCH` in both Python and Rust.

### Day 3 — Polarized Triad Completion & `eis/` Bridge (`ImmuneScreenPort`)
- **Objective:** Extend binary `(O^+, O^-)` to the full four-polarity vocabulary (`CONSTRUCTIVE`, `INTERROGATIVE`, `CORRECTIVE`, `GATE`) and wire the fail-closed `ImmuneScreenPort` boundary to `experiments/pfp/eis/`.
- **Deliverables:**
  - `VERTEX`, `EDGE`, and `TREE` anti-op graft checkers with dual-control fixture enforcement (positive detection + negative control).
  - First `experiments/pfp/eis/` slice implementing `ImmuneScreenPort`, two-signal danger gate, and thymus negative-selection stub with zero silent fallbacks.
  - Lean proof of detection–repair orthogonality and finding non-erasure monotonicity (Prime Laws 4 and 8).
- **Falsifier / Exit Check:** Injecting a missing immune host or empty thymus evidence returns a typed refusal (`DETECTOR_FAILED` / `DETECTOR_UNAVAILABLE` / `INVALID_FALSE_POSITIVE`) with zero constructive executor calls.

### Day 4 — Type Registry Drift Gate & `actors/` Slice Manifests
- **Objective:** Port the single-source canonical vocabulary drift gate (`operad_type_registry`) and connect `AgentSlice` manifests to `experiments/pfp/actors/`.
- **Deliverables:**
  - Canonical `operad_canon.json` schema inside `experiments/pfp/operads/` checked against Python, Rust, and Lean enum definitions (`declares` / `uses` / `part` roles).
  - First `experiments/pfp/actors/` slice defining concrete 4-wing capability slice manifests (`Techne`, `Panepistimion`, `Ooutwire`, `Thanatos`) with non-empty licensed operation sets (replacing the empty legacy `{"agents": {}}` manifest).
  - Cross-wing orthogonality check requiring at least two distinct wings on review trees.
- **Falsifier / Exit Check:** Adding an undeclared enum variant or unlicensed op to a manifest fails the drift/confinement gate with exit code 1.

### Day 5 — Bounded Host Executors, `workflows/` DDC Tapes & Append-Only Receipts
- **Objective:** Connect `OpResolver` plans to deterministic, side-effect-explicit host callbacks and wire execution traces to `experiments/pfp/workflows/`.
- **Deliverables:**
  - Rust-owned ordered execution plan emitter (`OperadPlan`) consumed by Python callbacks without delegating tree validation back to Python (mirroring the poisoned-oracle control in `008_oeop/atlas/27`).
  - First `experiments/pfp/workflows/` slice mapping operadic steps to the 8-letter DDC alphabet (`E, R, C, I, Λ, D, M, T`) and append-only hash-chained receipt logs with head commitment `(total_entries, last_entry_digest)`.
  - Tail-truncation adversarial test rejecting truncated logs.
- **Falsifier / Exit Check:** Poisoned Python oracle control confirms native plan ordering; truncating the final entry of a receipt log triggers a typed integrity refusal.

### Day 6 — `structurebench/` Constraints, `pciv/` Intake & `institutions/` Review Packets
- **Objective:** Port the 4-valued `StructureBench` evaluator and establish untrusted candidate intake from `pciv/` and non-authority review packets to `institutions/`.
- **Deliverables:**
  - 4-valued constraint outcome engine (`SATISFIED | VIOLATED | UNVERIFIABLE | NOT_APPLICABLE`) where `is_clean()` rejects any `UNVERIFIABLE` or vacuous pass.
  - First `experiments/pfp/pciv/` intake contract ensuring candidate skills/anti-skills arrive strictly as `PROPOSED` with zero auto-promotion.
  - First `experiments/pfp/institutions/` deliberation packet formatter consuming `DeliberationReceipt` chains for human review (`AuthorityEffect: None`).
- **Falsifier / Exit Check:** A candidate with a single `UNVERIFIABLE` constraint fails `is_clean()`; any bot self-promotion attempt returns `AUTHORITY_VIOLATION`.

### Day 7 — v1.0RC Hardening, Packaging & Human Sign-Off Packet
- **Objective:** Freeze v1.0RC across all six `experiments/pfp/` pillars, verify offline reproducibility, and prepare a human review packet for selective `omega_codex` integration (no automatic DAG or workspace promotion).
- **Deliverables:**
  - Full offline replay script verifying Lean 4.33.0, Python unittest, Rust `cargo test --offline` + `cargo clippy --offline`, cross-language `parity_vectors.json`, and relative-link/claim-hygiene audit.
  - Decision ADR for human author sign-off on: (a) whether `experiments/pfp/operads/lean4/` graduates into root `lean4/`, (b) whether `experiments/pfp/operads/code/rust/` graduates into `code/rust/Cargo.toml`, and (c) which verified claims enter `dag/derivation_dag.json` with explicit `holds_on` terms.
  - Complete negative-result and non-claim register documenting all unclosed items (e.g., symmetric operads, live provider transports, cross-party asymmetric signing).
- **Falsifier / Exit Check:** Clean replay on an isolated checkout with zero network calls, zero floats, zero `sorry`/custom Lean axioms, and 100% parity vector agreement.

---

## 3. Hard Gates Blocking Any Promotion Beyond `experiments/pfp/`

No artifact leaves `experiments/pfp/` into `dag/derivation_dag.json`, root `lean4/`, or `code/rust/` unless **all** of the following terms are met:

1. **Zero floats** in solver, residual, Treg, and somatic-decay code (verified by AST/type scan).
2. **Zero `sorry` and zero custom axioms** in Lean 4.33.0 (`#print axioms` within core Lean axioms only).
3. **Cross-language parity** between Python and standalone Rust on the frozen `parity_vectors.json` suite.
4. **Explicit `AuthorityEffect: None`** across all receipts, with human author consent required for any promotion decision.
5. **Claim ledger parity:** Every claim ID in `paper_claim_ledger.md` points to an existing file, symbol, and observed falsifier, with zero hype vocabulary.

---

## 4. Claim Discipline Summary

1. **What this document supports:** A concrete, staged 7-day engineering plan and pillar interface map from v0.0 to v1.0RC under `experiments/pfp/`.
2. **What it does not support:** Completion of Day-2 through Day-7 items, live execution of sibling pillars (`eis/`, `pciv/`, `actors/`, `institutions/`, `workflows/`), or production cutover.
3. **Narrowest defensible claim:** Specifies the planned milestones, boundary contracts, and falsifiers governing the v0.0 -> v1.0RC migration inside `experiments/pfp/`.
4. **Next check needed:** Complete Day-1 independent verification across `docs/`, `lean4/`, `code/`, `code/rust/`, `paper.md`, and `paper_claim_ledger.md`.
