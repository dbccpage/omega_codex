# Hermetic Packaging & Two-Tier Checksums

**Bounded Context:** `omega_engine_operations`  
**Location:** `omega_engine_education/documentation/14_the_omega_engine/omega_engine_operations/07_hermetic_packaging_and_two_tier_checksums.md`  
**Status:** Canonical Packaging Specification  
**AuthorityEffect:** `None`  

---

## 1. Hermetic Deposit Packaging Architecture

The research papers packaging engine implemented in [`use_cases/deposit_packaging.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_research_papers/use_cases/deposit_packaging.py) and [`infrastructure/persistence/deposit_envelope_builder.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_research_papers/infrastructure/persistence/deposit_envelope_builder.py) produces standalone, self-contained deposit archives suitable for long-term open science preservation (Zenodo, arXiv, institutional repositories).

```mermaid
graph TD
    SRC["Source Book Directory<br/>(coda_atlas/F005_coda/cs_q)"] --> FILTER["Exclusion Filter Gate<br/>(Strip .git, .lake, .venv, pycache)"]
    FILTER --> MANIFEST["Manifest & Checksum Generator"]
    MANIFEST --> TIER1["SHA256SUMS.tier1<br/>(Core Scholarly Claims)"]
    MANIFEST --> TIER2["SHA256SUMS.tier2<br/>(Reproducibility Assets)"]
    TIER1 --> ZIP["Deterministic Zip Bundler<br/>(Fixed timestamps & permissions)"]
    TIER2 --> ZIP
    ZIP --> ARCHIVE["Hermetic Deposit Archive<br/>(P005_csq_deposit.zip)"]
```

---

## 2. The Exclusion Filter Gate (Deposit Purity)

To prevent packaging internal developer state, large temporary caches, or non-deterministic test artifacts, the packaging engine enforces a strict exclusion gate:

### Forbidden Patterns & Directories:

| Category | Excluded Patterns | Rationale |
| :--- | :--- | :--- |
| **Version Control** | `.git/`, `.gitignore`, `.gitattributes`, `.gitmodules` | Prevents repository history leakage; archive must be standalone |
| **Compiler & Lake Caches** | `.lake/`, `build/`, `*.olean`, `*.ilean`, `*.c` | Lean 4 binaries are platform-dependent; source `.lean` files are preserved |
| **Python Virtual Envs** | `.venv/`, `venv/`, `env/`, `site-packages/` | Machine-specific binaries and large dependencies |
| **Bytecode & Interpreter**| `__pycache__/`, `*.pyc`, `*.pyo`, `*.pyd` | Non-deterministic compiled bytecode |
| **Test & Tool Caches** | `.pytest_cache/`, `.mypy_cache/`, `.ruff_cache/`, `htmlcov/` | Ephemeral developer feedback; not part of scholarly paper |
| **Jupyter Checkpoints** | `.ipynb_checkpoints/` | Uncommitted autosave drafts |
| **Execution Intelligence**| `_intelligence/`, `runs/`, `.tmp*` | Run histories and local worker scratchpads |

### Size Fences:
- **Maximum File Size**: $64\text{ MB}$ per individual file. Larger data files must be deposited separately with DOI citations.
- **Maximum Archive Payload**: $256\text{ MB}$ uncompressed total.

---

## 3. Two-Tier Checksum Manifest Parity

To protect against bit rot and guarantee tamper-evident reproducibility, the packaging pipeline generates a two-tier cryptographic checksum manifest:

### 3.1 Tier 1: Core Scholarly Identity (`SHA256SUMS.tier1`)
Tier 1 contains the minimal, immutable core defining the intellectual work:
- `monograph.md`: The complete markdown manuscript.
- `metadata.yaml`: Package metadata and EADC address.
- `references.bib`: Complete BibTeX bibliography.
- `claims/claim_ledger.json`: The 1:1 claim ledger.
- `claims/primitive_diffs.json`: Discrete deformation ledger.

If any byte of Tier 1 changes, the intellectual content of the monograph is considered altered.

### 3.2 Tier 2: Companion Reproducibility Assets (`SHA256SUMS.tier2`)
Tier 2 binds all computational and formal verification code supporting Tier 1:
- `code/solver.py`: Deterministic computational solver.
- `code/notebook.ipynb`: Companion demonstration notebook.
- `proofs/lakefile.lean`: Lean 4 package declaration.
- `proofs/src/*.lean`: Formal Lean 4 proof source files.
- `evidence/receipt.json`: Signed verification receipt.

### 3.3 Verification Invariants
During the 52-point republication gate:
1. Every file present in the package must appear in either Tier 1 or Tier 2.
2. Every hash listed in the manifest must exactly match the on-disk SHA-256 digest (`hashlib.sha256(bytes).hexdigest()`).
3. Zero orphan files or unhashed assets are permitted.

---

## 4. Deterministic Zip Bundling Protocol

Standard zip utilities generate non-deterministic archives due to fluctuating timestamps, system-specific file permissions, and variable file ordering. The `DepositEnvelopeBuilder` guarantees bit-for-bit reproducible packaging:

1. **Strict Ordinal File Sorting**: Files are inserted into the archive in strict UTF-8 byte order:
   ```python
   sorted_paths = sorted(files, key=lambda p: str(p).encode("utf-8"))
   ```
2. **Normalized Timestamps**: All zip entry modification times are clamped to a deterministic epoch (e.g. `1980-01-01 00:00:00 UTC` or the parent git commit timestamp).
3. **Normalized Permissions**: File attributes are normalized:
   - Regular files: `0o644` (`-rw-r--r--`).
   - Directories: `0o755` (`drwxr-xr-x`).
4. **Compression Consistency**: Standard DEFLATE compression with fixed compression level 9.

This ensures that running `package` multiple times on identical source files produces bit-identical zip archives with identical SHA-256 hashes.
