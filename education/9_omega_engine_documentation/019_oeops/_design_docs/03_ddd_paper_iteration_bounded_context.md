# Paper Iteration Bounded Context: DDD Entity, Aggregate, and Value Object Spec

**Status:** APPROVED ARCHITECTURAL SPECIFICATION  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/03_ddd_paper_iteration_bounded_context.md`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), OEARS Standards  
**AuthorityEffect:** `None`

---

## 1. Domain Overview & Purpose

The **Paper Iteration** bounded context (`omega_engine_operations/domain/paper_iteration`) manages the lifecycle of scientific preprints and technical research packages under OEARS (Omega Engine Agentic Research Swarm) governance. It coordinates LaTeX compilation, claim ledger bijection checks, reviewer notebook verification, and public PDF generation.

```text
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                              Paper Package Aggregate                                   │
│                                                                                        │
│  ┌──────────────────────────────────────────────────────────────────────────────────┐  │
│  │                          PaperPackage (Aggregate Root)                           │  │
│  │   - paper_id: PaperPackageId                                                     │  │
│  │   - root_path: PackageRootPath                                                   │  │
│  │   - stage: OearsStage (STAGE_0_INVENTORY .. STAGE_5_BUILD)                       │  │
│  │   - craft_gates: CraftGateStatus                                                 │  │
│  │   - claim_ledger: ClaimLedger                                                    │  │
│  └────────────────────────────┬─────────────────────────────┬───────────────────────┘  │
│                               │                             │                          │
│                ┌──────────────┴──────────────┐┌─────────────┴─────────────┐            │
│                │     PaperClaim (Entity)     ││   Strongly-Typed VOs      │            │
│                │ - claim_id: ClaimId         ││ - PaperPackageId (VO)     │            │
│                │ - statement: ClaimStatement ││ - ClaimId (Value Object)  │            │
│                │ - formal_anchor: LeanAnchor ││ - CoveragePercent (VO)    │            │
│                │ - code_anchor: CodeAnchor   ││ - Sha256Checksum (VO)     │            │
│                └─────────────────────────────┘└───────────────────────────┘            │
└────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Core Entities, Aggregates & Value Objects

### 2.1 Aggregate Root: `PaperPackage`

- **Identity**: `PaperPackageId` (e.g. `paper:000_primitive_axiomatics`).
- **Invariants**:
  - Craft gate rule: Python test coverage must be $\ge 95\%$.
  - Reviewer notebook limit: at most 2 standalone reviewer notebooks permitted.
  - Claim ledger bijection: every claim in `claims_ledger.yaml` must map 1-to-1 with a Lean 4 theorem or verified unit test.
  - Root directory hygiene: scratch directories (`docs/rt/`, `docs/dev_rips/`, `docs/scratchpad/`) must be purged prior to stage 5 build.
- **Domain Methods**:
  - `verify_craft_gates() -> Result[CraftGateReceipt, Refusal]`
  - `validate_claim_bijection() -> Result[ClaimBijectionReceipt, Refusal]`
  - `build_public_pdf(compiler: LatexCompilerPort) -> Result[PdfArtifact, Refusal]`

### 2.2 Strongly-Typed Value Objects

- **`PaperPackageId`**: Strongly-typed path-derived package identifier.
- **`ClaimId`**: Unique claim identifier (e.g. `CLM-001`).
- **`CoveragePercent`**: Bounded floating point $[0.0, 100.0]$ with $\ge 95.0$ gate validation.
- **`Sha256Checksum`**: 64-character hexadecimal SHA-256 hash.

---

## 3. Ports & Adapters Architecture

### 3.1 Domain Ports (`domain/paper_iteration/ports.py`)

```python
class LatexCompilerPort(Protocol):
    def compile_latex(self, source_path: PackageRootPath) -> Result[PdfArtifact, Refusal]: ...
    def verify_citations(self, source_path: PackageRootPath) -> Result[CitationReport, Refusal]: ...
```

### 3.2 Infrastructure Adapters (`infrastructure/paper_iteration/`)

- `PandocPdflatexAdapter`: Subprocess adapter invoking Pandoc + pdflatex.
- `ClaimRegistryAdapter`: JSON/YAML reader validating claim maps against test outputs.

---

## 4. Railway-Oriented Programming (ROP) & Errors

- `REFUSAL_COVERAGE_BELOW_GATE`: Python test coverage is below $95\%$.
- `REFUSAL_CLAIM_BIJECTION_FAILED`: One or more paper claims lack formal proof/code anchors.
- `REFUSAL_DIRTY_PACKAGE_ROOT`: Forbidden scratch/prep directories present in package root.
