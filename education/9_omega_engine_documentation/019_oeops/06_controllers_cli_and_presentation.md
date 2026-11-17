# Controllers, CLI & Presentation Layer

**Bounded Context:** `omega_engine_operations`  
**Location:** `omega_engine_education/documentation/14_the_omega_engine/omega_engine_operations/06_controllers_cli_and_presentation.md`  
**Status:** Canonical Interface Specification  
**AuthorityEffect:** `None`  

---

## 1. Unified Swarm CLI (`controllers/cli.py`)

The primary operator interface for the research papers engine is the unified CLI entrypoint implemented in [`controllers/cli.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_research_papers/controllers/cli.py).

### 1.1 Invocation Syntax
The CLI can be executed directly as a Python module:

```bash
py -3.12 -m omega_engine_research_papers.controllers.cli <subcommand> [options]
```

### 1.2 Subcommand Reference

```text
┌──────────────────────┬──────────────────────────────────────────────────────────────────┐
│ Subcommand           │ Functional Description                                           │
├──────────────────────┼──────────────────────────────────────────────────────────────────┤
│ generate             │ Scaffold a new monograph directory with canonical files & layout │
│ audit-claims         │ Scan markdown text for forbidden hype verbs and claim hygiene    │
│ red-team             │ Execute Old Man ChatGPT adversarial critique against a paper     │
│ gate52               │ Evaluate the domain-model 52-point republication gate            │
│ republication-gate   │ Stage Ω Canonical Zenodo Republication Referee Gate              │
│ anti-skills          │ Query and inspect the 79 active anti-skills register             │
│ run-swarm            │ Orchestrate a multi-perspective 4-wing peer-review bout          │
│ package              │ Create a hermetic, cache-free Zenodo deposit ZIP archive         │
│ reconcile            │ Run the diagnostic reconciliation loop across coda_atlas/        │
│ lake-totality        │ Run Lean 4 Lake totality sync guard on book proof artifacts      │
│ verify-channel-e     │ Verify Channel E malformed input handling & tamper resistance    │
└──────────────────────┴──────────────────────────────────────────────────────────────────┘
```

#### Detailed Subcommand Usage:

1. **`republication-gate`**:
   ```bash
   py -3.12 -m omega_engine_research_papers.controllers.cli republication-gate \
       --paper-path coda_atlas/F005_coda/cs_q \
       --output receipt.json \
       --pretty
   ```
   Evaluates all 52 checks (27 static predicates + 25 dynamic obligations), emits a cryptographically sealed receipt, and prints a formatted referee report.

2. **`harmonize` / `reconcile`**:
   ```bash
   py -3.12 -m omega_engine_research_papers.controllers.cli reconcile \
       --atlas-root coda_atlas \
       --check-lake \
       --json
   ```
   Scans the atlas, checks Lake proof totality, and reports clean vs obstructed assets.

3. **`lake-totality`**:
   ```bash
   py -3.12 -m omega_engine_research_papers.controllers.cli lake-totality \
       --book coda_atlas/F005_coda/cs_q \
       --lake-root proofs/
   ```
   Audits Lean 4 Lake compilation and `#print axioms` honesty.

4. **`package`**:
   ```bash
   py -3.12 -m omega_engine_research_papers.controllers.cli package \
       --id P005_CSQ \
       --title "Canonical Stratified Quantum Mechanics" \
       --source-dir coda_atlas/F005_coda/cs_q \
       --output-zip releases/P005_csq_deposit.zip
   ```
   Builds a pure, hermetically sealed release archive with two-tier checksum manifests.

---

## 2. Presentation Layer (`controllers/report_presenter.py`)

The presentation layer formats machine receipts into legible terminal displays:

```mermaid
graph LR
    RECEIPT["Verification / Gate Receipt<br/>(Machine JSON)"] --> PRESENTER["ReportPresenter"]
    PRESENTER --> T1["Boxed Summary Badges<br/>([PASS], [FAIL], [REFUSAL])"]
    PRESENTER --> T2["Category Breakdown Tables"]
    PRESENTER --> T3["Residual Remediation Punch Lists"]
```

### 2.1 ANSI & Box Formatting
[`ReportPresenter`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_research_papers/controllers/report_presenter.py) renders clean unicode borders:

```text
┌────────────────────────────────────────────────────────────────────────┐
│ STAGE Ω: CANONICAL ZENODO REPUBLICATION REFEREE GATE                   │
│ Target: coda_atlas/F005_coda/cs_q                                      │
│ Status: [PASS] (52 / 52 Checks Verified)                               │
│ AuthorityEffect: None                                                  │
└────────────────────────────────────────────────────────────────────────┘
```

### 2.2 Table Layouts
Presents category metrics clearly:

```text
 Category            Total Checks   Passed   Failed   Status
─────────────────────────────────────────────────────────────
 1. Structure                   6        6        0   CLEAN
 2. Frontmatter                 5        5        0   CLEAN
 3. Body & Markdown             7        7        0   CLEAN
 4. Mathematical Rigor          9        9        0   CLEAN
 5. Code & Data                 8        8        0   CLEAN
 6. Bibliography                6        6        0   CLEAN
 7. Checksums                   5        5        0   CLEAN
 8. Packaging Purity            6        6        0   CLEAN
─────────────────────────────────────────────────────────────
 Total                         52       52        0   VERIFIED
```

---

## 3. Platform & Windows Encoding Invariants

To guarantee seamless execution across development workstations without encoding crashes:

1. **Explicit UTF-8 Reconfiguration**: `_configure_console_utf8()` dynamically reconfigures `sys.stdout` and `sys.stderr` to `encoding="utf-8"`, preventing Windows `cp1252` encoding errors when printing Greek runes ($\Phi_1, \Gamma_2, \Lambda$) or box-drawing glyphs.
2. **Deterministic Exit Codes**:
   - `0`: All verification checks passed cleanly.
   - `1`: Gate refusal or validation failure (prints remediation list).
   - `2`: CLI invocation or argument syntax error.
3. **Piped Machine Readability**: Adding `--json` suppresses terminal box art and emits pure RFC 8785 Canonical JSON to stdout for automated piping.
