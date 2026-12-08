# Packaging & Clean Architecture Bounded Context: DDD Entity, Aggregate, and Value Object Spec

**Status:** APPROVED ARCHITECTURAL SPECIFICATION  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/04_ddd_packaging_and_clean_arch_bounded_context.md`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), Monorepo Layout Hygiene  
**AuthorityEffect:** `None`

---

## 1. Domain Overview & Purpose

The **Packaging & Clean Architecture** bounded context (`omega_engine_operations/domain/packaging`) serves as the architectural auditor and release packaging engine. It enforces the strict Inward Dependency Rule, exact-type equality invariants across Value Objects, UTF-8 BOM cleanliness, and automated package boundary audits across the monorepo estate.

```text
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                              Package Audit Aggregate                                   │
│                                                                                        │
│  ┌──────────────────────────────────────────────────────────────────────────────────┐  │
│  │                         PackageAuditRoot (Aggregate Root)                        │  │
│  │   - package_id: PackageId                                                        │  │
│  │   - root_path: EstatePackagePath                                                 │  │
│  │   - layer_conformance: LayerConformanceStatus                                    │  │
│  │   - import_violations: Sequence[ImportViolation]                                │  │
│  │   - bom_violations: Sequence[BomViolation]                                      │  │
│  └────────────────────────────┬─────────────────────────────┬───────────────────────┘  │
│                               │                             │                          │
│                ┌──────────────┴──────────────┐┌─────────────┴─────────────┐            │
│                │    ImportViolation (Entity) ││   Strongly-Typed VOs      │            │
│                │ - source_file: SourcePath   ││ - PackageId (VO)          │            │
│                │ - forbidden_target: Module  ││ - LayerLevel (VO)         │            │
│                │ - ast_line_number: int      ││ - EstatePackagePath (VO)  │            │
│                │ - violation_rule: RuleId    ││ - BomCleanStatus (VO)     │            │
│                └─────────────────────────────┘└───────────────────────────┘            │
└────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Core Entities, Aggregates & Value Objects

### 2.1 Aggregate Root: `PackageAuditRoot`

- **Identity**: `PackageId` (e.g. `pkg:omega_engine_woland`).
- **Invariants**:
  - Inward Dependency Invariant: `domain` cannot import `use_cases`, `infrastructure`, `controllers`, or `entrypoints`.
  - Byte-Level BOM Invariant: zero files may contain UTF-8 Byte Order Marks (`\xef\xbb\xbf`).
  - Strict Ordinal UTF-8 Sorting: all JSON manifest path arrays must be sorted by `s.encode('utf-8')`.
- **Domain Methods**:
  - `audit_ast_imports(source_tree: SourceAstTree) -> Result[LayerConformanceStatus, Refusal]`
  - `audit_bom_encoding(file_list: Sequence[SourcePath]) -> Result[BomAuditReport, Refusal]`
  - `generate_release_manifest() -> Result[ReleaseManifest, Refusal]`

### 2.2 Strongly-Typed Value Objects

- **`PackageId`**: Unique immutable identifier for estate packages.
- **`LayerLevel`**: Closed enum (`DOMAIN`, `USE_CASES`, `INFRASTRUCTURE`, `CONTROLLERS`, `FRONTEND`).
- **`ImportRule`**: Policy definition specifying allowed vs disallowed import directions.

---

## 3. Ports & Adapters Architecture

### 3.1 Domain Ports (`domain/packaging/ports.py`)

```python
class AstScannerPort(Protocol):
    def parse_ast(self, file_path: SourcePath) -> Result[AstModule, Refusal]: ...
    def scan_import_statements(self, file_path: SourcePath) -> Result[Sequence[ImportStatement], Refusal]: ...
```

### 3.2 Infrastructure Adapters (`infrastructure/packaging/`)

- `PythonAstScannerAdapter`: Uses Python `ast` module to analyze import trees.
- `FileSystemByteScannerAdapter`: Fast binary reader checking initial file bytes for BOM markers.

---

## 4. Railway-Oriented Programming (ROP) & Errors

- `REFUSAL_INWARD_DEPENDENCY_VIOLATION`: Domain code attempted to import an outer layer.
- `REFUSAL_BOM_DETECTED`: One or more source files contain UTF-8 BOM encoding.
- `REFUSAL_ORDINAL_SORT_MISMATCH`: Manifest path array is not in strict ordinal UTF-8 order.
