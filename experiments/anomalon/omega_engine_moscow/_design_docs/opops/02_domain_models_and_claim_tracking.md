# Domain Models & Formal Claim Tracking

**Bounded Context:** `omega_engine_operations`  
**Location:** `omega_engine_education/documentation/14_the_omega_engine/omega_engine_operations/02_domain_models_and_claim_tracking.md`  
**Status:** Canonical Domain Specification  
**AuthorityEffect:** `None`  

---

## 1. The `PaperPackage` Aggregate Root

The central domain entity in the research papers engine is the `PaperPackage`, representing a complete, self-contained, hermetic mathematical monograph package ready for verification, refereeing, and deposit.

### Canonical Directory Layout:
Every `PaperPackage` conforms to the canonical 6-part directory structure:

```text
paper_package_root/
├── monograph.md             # Canonical Markdown manuscript with YAML frontmatter
├── metadata.yaml            # Machine-readable package metadata & deposit manifest
├── references.bib           # Curated BibTeX bibliography with DOIs
├── claims/
│   ├── claim_ledger.json    # Machine-readable 1:1 claim ledger
│   └── primitive_diffs.json # Discrete calculus PrimitiveDifference ledger
├── proofs/                  # Optional companion formal proof code (Lean 4)
│   ├── lakefile.lean        # Hermetic Lake package configuration
│   └── src/*.lean           # Formalized Lean 4 proof modules
├── code/                    # Companion computational solvers & notebooks
│   ├── solver.py            # Reproducibility solver script
│   └── notebook.ipynb       # Verified companion Jupyter notebook
└── evidence/                # Hash-bound execution receipts & witness bundles
    ├── receipt.json         # Master verification receipt
    └── SHA256SUMS           # Baseline cryptographic checksums
```

---

## 2. Paper Specification & EADC Addressing

### 2.1 EADC Classification Scheme
Monographs are formally classified under the **Encyclopedic Anomalon Decimal Classification (EADC)** scheme:

$$\text{Address Format: } \mathbf{EA:FFF.SSS.BBB}$$

- **`FFF` (Family)**: Three-digit high-level research field (e.g. `005` for CODA & Discrete Deformation Calculus, `001` for Foundational Mathematics, `003` for Finite Quantum Mechanics).
- **`SSS` (Series)**: Series slug or topic identifier (e.g. `coda`, `fsp`, `rsi`, `mub6`).
- **`BBB` (Book / Monograph)**: Three-digit monograph ordinal (e.g. `001`, `002`).

```python
@dataclass(frozen=True)
class EADCAddress:
    """Value object representing an EADC decimal classification address."""

    family: str
    series: str
    book: str

    @classmethod
    def parse(cls, raw: str) -> Result[EADCAddress, Refusal]:
        pattern = r"^EA:([0-9]{3})\.([a-z0-9_-]+)\.([0-9]{3})$"
        match = re.match(pattern, raw.strip())
        if not match:
            return Err(Refusal("INVALID_EADC", f"Invalid EADC address: {raw}"))
        return Ok(cls(match.group(1), match.group(2), match.group(3)))
```

### 2.2 Frontmatter Contract
The YAML frontmatter of `monograph.md` must strictly contain:
- `title`: Non-empty paper title.
- `authors`: Sequence of author strings or contributor identities.
- `eadc`: Canonical EADC address string matching the directory location.
- `abstract`: Scoped summary stating supports, non-supports, and evidence scope.
- `msc2020`: Sequence of Mathematics Subject Classification codes (e.g. `55U05`, `18N50`).
- `license`: Open access license (e.g. `CC-BY-4.0`).
- `authority_effect`: Must declare `"None"`.

---

## 3. Claim Ledger & Epistemic Taxonomy

Every empirical, mathematical, or structural assertion in a monograph must be explicitly registered in a `ClaimLedger`.

### 3.1 Claim Epistemic Tiers
Claims are segregated into four strictly typed epistemic statuses:

| Epistemic Status | Allowed Verbs | Evidence Requirement | Forbidden Verbs |
| :--- | :--- | :--- | :--- |
| **`CLAIM_TOY`** | "demonstrates in toy setting", "is consistent with", "suggests" | Unit test execution trace, small-state simulation | "proves", "guarantees", "universally" |
| **`CLAIM_EMPIRICAL`** | "supports", "observed on dataset", "indicates" | Benchmark run receipts, confidence intervals | "proves", "mathematically verifies" |
| **`CLAIM_MECHANIZED`** | "mechanized in Lean 4", "formal proof verified" | Closed Lean 4 `#print axioms` receipt | "flawless", "weaponized" |
| **`CLAIM_CONJECTURE`**| "conjectured", "hypothesized", "proposed" | Formal mathematical statement + motivation | "established", "verified" |

### 3.2 `ClaimRecord` Value Object
```python
@dataclass(frozen=True)
class ClaimRecord:
    """Value object representing one registered mathematical claim."""

    claim_id: str               # e.g. "CLM-CODA-001"
    statement: str              # Concise mathematical proposition
    status: ClaimStatus         # CLAIM_TOY, CLAIM_EMPIRICAL, etc.
    monograph_locus: str        # e.g. "monograph.md#L142-L168"
    evidence_paths: tuple[str, ...]
    lean_module: str | None     # e.g. "CodaAtlas.F005.CsQ.Theorem1"
    proof_term_hash: str | None # SHA-256 of compiled proof term
    carrier_dimension: int | None
    witness_residual: Fraction | None
```

### 3.3 1:1 Claim Bijection Invariant
The use case [`Verification52Gate`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_research_papers/use_cases/verification_52_gate.py) verifies an exact bijection between:
1. Every claim asserted in the body of `monograph.md`.
2. Every entry recorded in `claims/claim_ledger.json`.
3. Every test function in `tests/` or theorem in `proofs/src/`.
Zero orphaned claims or unreferenced proofs are permitted.

---

## 4. `PrimitiveDifference` Ledger & Carrier Honesty

In discrete deformation calculus, progress occurs by applying discrete transformations that alter state. The carrier honesty invariant dictates that:
1. Every difference primitive $\Delta_i$ must specify its exact source carrier $X$ and target carrier $Y$.
2. Indices must remain strictly within declared carrier boundaries ($0 \le k < |X|$).
3. The carrier size change $\Delta |X| = |Y| - |X|$ must match the formal operation type.

```python
@dataclass(frozen=True)
class PrimitiveDifference:
    """Value object recording a validated atomic discrete calculus step."""

    step_index: int
    operation: str              # "INCLUSION", "CONTRACTION", "HOMOTOPY"
    source_carrier_hash: str
    target_carrier_hash: str
    residual_norm: Fraction
    is_closed: bool
```

---

## 5. Lean 4 Lake Totality Receipts

When companion proofs are included under `proofs/`, verification requires evaluating Lake totality via [`use_cases/lake_totality_guard.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_research_papers/use_cases/lake_totality_guard.py):

```python
@dataclass(frozen=True)
class LakeTotalityReceipt:
    """Receipt verifying Lean 4 Lake compilation and axiom completeness."""

    book_eadc: str
    lakefile_path: str
    modules_checked: tuple[str, ...]
    axiom_audit: tuple[tuple[str, tuple[str, ...]], ...]  # (theorem, (axioms,))
    sorry_count: int
    is_total: bool
    lake_build_exit_code: int
    receipt_sha256: str
    authority_effect: str = "None"
```

A paper claiming mechanized proofs fails Stage $\Omega$ verification if `sorry_count > 0` or if unadmitted non-standard axioms are detected in `#print axioms`.

---

## 6. The 79-Item Active Anti-Skills Register

The research papers engine maintains a live register of **79 active anti-skills** (`domain/models/anti_skills.py`), preventing common AI coding and mathematical writing failures:

### Representative Anti-Skills:
- **`ANTI-NOTEBOOK-OUTPUT-DRIFT`**: Prevents commiting notebooks with out-of-sync execution counts or stale inline cell outputs.
- **`ANTI-UNMECHANIZED-HYPE`**: Blocks claiming a theorem is "mathematically proven" when only a toy Python script was executed.
- **`ANTI-FLOATING-POINT-EQUALITY`**: Enforces exact rational comparisons (`fractions.Fraction`) in solvers instead of IEEE 754 floats.
- **`ANTI-ORPHANED-CLAIM`**: Fails verification if a claim is mentioned in the abstract but missing from the claim ledger.
- **`ANTI-MISSING-CARRIER-HONESTY`**: Detects spans or discrete maps that exceed their declared carrier sizes.
- **`ANTI-BARE-URLS`**: Blocks unformatted bare URLs violating GFM standards (MD034).
