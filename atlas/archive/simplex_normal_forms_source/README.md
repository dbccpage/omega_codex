# Simplex Normal Forms

**Boundary-Certified Data Architecture, Relational Normalization, Cochain Retraction & Representation Transport (`CODA_MUR`)**  
**Epistemic Standard:** Landau Rigor / Claim Discipline Compliant (`AuthorityEffect: None`, `certified_implies_authorized: false`)

[![Deployment: Render](https://img.shields.io/badge/Deploy-onrender.com-46e3b7)](https://render.com)
[![Adoption Guide: IMPORT_GUIDE.md](https://img.shields.io/badge/Adoption_Guide-IMPORT__GUIDE.md-10b981)](IMPORT_GUIDE.md)
[![Wiki: 112 Normal Forms](https://img.shields.io/badge/Wiki-112_Normal_Forms-2563eb)](https://github.com/dbccpage/simplex-normal-forms/wiki)
[![Contracts: 112 Validated](https://img.shields.io/badge/Contracts-112_YAML_Specs-16a34a)](normal_forms/)
[![SVGs: 112 Visual Diagrams](https://img.shields.io/badge/Diagrams-112_SVGs-7c3aed)](normal_forms/)

![Simplex Normal Forms Architecture](normal_forms/simplex-normal-forms.svg)

---

## 🌟 Interactive Web MVP: Simplex-NF Studio

Experience the core theoretical and engineering capabilities of `simplex-normal-forms` in real time:

**Live URL:** [smplxnf.anomalon.com](https://smplxnf.anomalon.com). On 2026-11-02,
HTTPS and all 15 API smoke checks passed on the separate `smplxnf-live` Render
service. Full live browser acceptance remains incomplete.

### Four Flagship Engineering Workbenches
1. **Relational Synthesis & Tableau Chase Studio (Flagship Landing View):** Interactive attribute closure, candidate key derivation, prime/non-prime attribute partitioning, minimal canonical cover, Bernstein (1976) dependency-preserving 3NF synthesis, Tsou-Fischer BCNF decomposition trees, and step-by-step Tableau Chase verification with spurious tuple counterexample witnesses.
2. **Streaming BQNF Delta Repair Simulator:** Incremental Change Data Capture (CDC) boundary maintenance, signed coboundary delta calculation, priority-queue extremum cochain tracking in $O(\log K)$ without base table scans, and dynamic dyadic-bucket $\epsilon$-quantile sketch rebalancing under skewed streams.
3. **NF-IR Compiler Explorer:** Functional-dependency lowering into SQLite triggers (`BEFORE INSERT/UPDATE`), Python guards, and counterexample fixtures, with a constructed subsumption comparison. The four-layer library architecture includes operadic wiring; this endpoint does not execute arbitrary wiring DAGs or compile the full contract catalog.
4. **AI Agent LossLedger Gateway:** Context projection and token budget truncation for RAG and Model Context Protocol (MCP) tool pipelines with cryptographic SHA-256 Merkle `LossLedger` generation, exact additive token conservation ($\text{retained} + \text{truncated} == \text{source}$), and strict authority firewall gating (`certified_implies_authorized: false`).

🚀 **Step-by-Step Developer Integration Guide:** [`IMPORT_GUIDE.md`](IMPORT_GUIDE.md)

## Atlas

The reader entry is [`atlas/atlas.md`](atlas/atlas.md), organized by the five regimes. It links the [archive](atlas/archive/00-reading-note.md), the [contract register](atlas/archive/09-contract-register.md), and the [claim ledger](atlas/atlas_claim_ledger.md). Machine-readable dependencies and replay receipts are in [`dag/derivation_dag.json`](dag/derivation_dag.json). The YAML contracts remain in [`normal_forms/`](normal_forms/).

---

## 1. What Is Simplex Normal Forms?

Classical database theory (Codd 1970–1974, Fagin 1977–1981, Date & Darwen 2002–2012) defines normal forms (`1NF` through `6NF`, `BCNF`, `EKNF`, `ETNF`, `DKNF`) for **data at rest**: a single relational schema evaluated against functional, multivalued, and join dependencies.

Modern software and scientific computing architectures operate across four additional regimes where classical at-rest normalization is silent:
1. **Data at Rest (`shape`):** Eliminating update/insertion/deletion anomalies with lossless join reconstruction (`1NF`–`6NF`, `BCNF`, `EKNF`, `ETNF`, `RFNF`, `SKNF`).
2. **Data in Motion (`change` / `BQNF`):** Incremental view and cache maintenance under Change Data Capture (`INSERT`/`UPDATE`/`DELETE`) streams via the homological quotient $Q^1 = C^1 / \operatorname{im}(d^0)$, priority-queue extrema cochains, and $\epsilon$-BQNF quantile sketches.
3. **Data in Representation (`coda` / `CODA_MUR`, `representation`, `transport`, `compilation`):** Certified representation transport ([`nf.coda.mur_transport`](normal_forms/nf.coda.mur_transport.yaml), replacing legacy `CODA_MUR`), enforcing that updates commute with representation changes up to an explicit **Loss Ledger** (`coda_mur.unmapped_field_drop`).
4. **Data under Observation (`epistemic`, `authority`, `evidence`):** Observer-relative freshness posets, epistemic quotient kernels (`EQNF`), observer distinguishability pseudometrics (`ODNF`), cryptographic Merkle trace receipts (`TMNF`), and strict separation of certification from authorization (`certified_implies_authorized: false`).
5. **Simplicial, Cochain & Physical Substrates (`topology`, `physics`, `runtime`, `derivation`):** Simplicial boundary nilpotency ($\partial^2 = 0$), discrete Hodge decomposition ($C^1 = \operatorname{im} d_0 \oplus H^1 \oplus \operatorname{im} d_1^*$), exact rational zero-duality-gap witnesses (`ZFNF`), discrete Regge calculus, Lorentzian CDT foliation, and Fermion Sign Problem normal forms (`BSS-NF`, `MIC-NF`, `BQNF-FSIGN`).

---

## 2. Visual Overview

| Boundary-Quotient Normal Form (`BQNF`) | Observer-Relative Ontology |
| :---: | :---: |
| ![BQNF Diagram](normal_forms/bqnf.svg) | ![Observer Ontology Diagram](normal_forms/observer.svg) |

---

## 3. Repository Structure

```text
simplex-normal-forms/
├── atlas/                      # Reader atlas, claim ledger, change log, and archive papers
│   └── archive/                # Ten reading papers, including the contract register
├── dag/                        # Derivation DAG index
│   └── derivations/            # Corpus slices, BQNF fixtures, and replay receipts
├── lean4/                      # Pinned Lean 4.35.0 package for the BQNF slice
├── code/rust/                  # Exact integer cochain checker and DAG integrity tests
├── code/python/                # Simulator replay adapter for supported BQNF cases
├── normal_forms/               # nf.<domain>.<form>.<yaml|md|svg> plus the verifier
│   ├── nf.<domain>.<form>.yaml # Contract
│   ├── nf.<domain>.<form>.md   # Normal-form page
│   ├── nf.<domain>.<form>.svg  # Diagram
│   ├── _golden_nfs/            # Meta-schemas, the naming rule, and the SQLite schema
│   ├── bqnf/                   # Boundary-quotient artwork and the BQNF package
│   ├── data/                   # JSON fixtures for CDC events, observers, orders, and certificates
│   ├── catalog.py              # CLI and library validator for all 112 contracts
│   ├── evaluator.py            # SQLite session evaluator (0NF->1NF, 5NF witness, BQNF CDC repair, S_N)
│   ├── ai.py                   # @coda_mur_projection and @observer_freshness_gate pipeline
│   ├── ir_kernel.py            # NF-IR Layer 1: Primitive WDP/OBNF witness micro-kernel (NFKernelSpec)
│   ├── ir_subsumption.py       # NF-IR Layer 2: Poset subsumption (NF_A <= NF_B) and dead-check elimination
│   ├── ir_wiring.py            # NF-IR Layer 3: Operadic DAG wiring (seq, par, guard) and Merkle loss chains
│   ├── ir_lowering.py          # NF-IR Layer 4: Python guards, SQLite triggers, and counterexample fuzzer
│   ├── domain/                 # Pure-Python relational, BQNF, ASRF, Hodge, and ZFNF verifiers
│   └── *_example.py            # Executable demos for BQNF, freshness, certificates, and reconciliation
├── web/                        # Simplex-NF Studio presentation layer (FastAPI backend & Tailwind SPA)
│   ├── app.py                  # REST API endpoints and static asset serving
│   ├── static/                 # Stylesheets, diagrams, and frontend JavaScript
│   ├── templates/              # High-contrast interactive workbench dashboard
│   └── requirements.txt        # Web tier dependencies (fastapi, uvicorn, pyyaml)
├── wiki/                       # Wiki home, sidebar, and essays. Form pages live in normal_forms/
├── tests/                      # Unit, replay, scalar-equivalence, and API verification
├── pyproject.toml              # Standard PEP 517/518 build definition for zero-friction pip install
├── render.yaml                 # Infrastructure-as-code blueprint for smplxnf.anomalon.com
├── IMPORT_GUIDE.md             # Developer adoption guide with 4 runnable integration blueprints
└── README.md                   # Repository documentation and entry point
```

---

## 4. Quickstart: Installation, Tests & Local Workbench

Install in development mode and run the full test suite in under thirty seconds:

```bash
# 1. Clone the repository
git clone https://github.com/dbccpage/simplex-normal-forms.git
cd simplex-normal-forms

# 2. Create and activate a clean virtual environment
python -m venv .venv
source .venv/bin/activate  # On Windows: .venv\Scripts\activate

# 3. Install in editable development mode with development and web dependencies
pip install -e ".[dev,web]"

# 4. Run the automated test suite (all tests pass)
pytest tests/ -v

# 5. Launch the interactive Simplex-NF Studio workbench locally
uvicorn web.app:app --reload --host 127.0.0.1 --port 8000
```

Verify the health check endpoint:
```bash
curl http://127.0.0.1:8000/healthz
# Output: {"status":"ok","service":"smplxnf-studio","version":"0.1.0"}
```

Then navigate to `http://127.0.0.1:8000` to interactively run relational synthesis, simulate CDC stream repairs, inspect lowered SQLite triggers, or test AI LossLedger context projections.

### Legacy CLI Demos

You can also run standalone command-line verification scripts directly:

```bash
# Validate all 112 normal-form contracts against standard.yaml
python -m normal_forms.catalog

# Run BQNF CDC stream evaluation demo
python -m normal_forms.paid_revenue_example

# Run unverified certificate refusal gate demo (certified != authorized)
python -m normal_forms.unverified_certificate_example

# Run observer-relative freshness SLA poset monotonicity demo
python -m normal_forms.observer_freshness_example

# Run cross-domain reconciliation & LossLedger verification demo
python -m normal_forms.reconciliation_example
```

---

## 5. Wiki & Architectural Documentation

Explore the **[GitHub Wiki](https://github.com/dbccpage/simplex-normal-forms/wiki)** (also mirrored locally in [`wiki/`](wiki/)):
- **[Wiki Home & Master Index](https://github.com/dbccpage/simplex-normal-forms/wiki/Home)** ([local `wiki/Home.md`](wiki/Home.md))
- **[Theory and Cochain Substrate](https://github.com/dbccpage/simplex-normal-forms/wiki/Theory-and-Cochain-Substrate)** ([local](wiki/Theory-and-Cochain-Substrate.md))
- **[Observer-Relative Ontology](https://github.com/dbccpage/simplex-normal-forms/wiki/Observer-Relative-Ontology)** ([local](wiki/Observer-Relative-Ontology.md))
- **[Concrete Worked Examples](https://github.com/dbccpage/simplex-normal-forms/wiki/Concrete-Examples)** ([local](wiki/Concrete-Examples.md))
- **[Relational Geometrodynamics & Physics Substrate](https://github.com/dbccpage/simplex-normal-forms/wiki/Relational-Geometrodynamics-and-Physics-Substrate)** ([local](wiki/Relational-Geometrodynamics-and-Physics-Substrate.md))
- **[External Developer Adoption & System Import Guide](IMPORT_GUIDE.md)** (4 runnable production integration blueprints)

---

## 6. Complete Normal Form Contract Register (112 Contracts)

112 contract files. The index lists 25 active and 87 draft entries, with
`nf.cohomology.acnf` also listed as deprecated. These lifecycle labels are
distinct from executable verification: contract metadata currently labels 35
executable, 75 verification-absent, and two unspecified. Catalog validation
checks document structure. Every contract includes a dedicated Wiki page and
visual SVG diagram.

| Contract YAML | Short Name | Full Name | Family | Status | Theory | Verification | Wiki & SVG Diagram |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| [`nf.change.bqnf_fermion_sign`](normal_forms/nf.change.bqnf_fermion_sign.yaml) | `BQNF-FSIGN` | Boundary-Quotient Normal Form Instance for the Fermion Sign Problem | `change` | `active` | proposed | executable | [Wiki](normal_forms/nf.change.bqnf_fermion_sign.md) • [SVG](normal_forms/nf.change.bqnf_fermion_sign.svg) |
| [`nf.change.rational_quotient`](normal_forms/nf.change.rational_quotient.yaml) | `RATIONAL_QUOTIENT` | Rational cochain quotient section | `change` | `active` | proposed | executable | [Wiki](normal_forms/nf.change.rational_quotient.md) • [SVG](normal_forms/nf.change.rational_quotient.svg) |
| [`nf.change.sign_switching`](normal_forms/nf.change.sign_switching.yaml) | `SIGN_SWITCHING` | Binary graph sign switching section | `change` | `active` | proposed | executable | [Wiki](normal_forms/nf.change.sign_switching.md) • [SVG](normal_forms/nf.change.sign_switching.svg) |
| [`nf.classical.1nf`](normal_forms/nf.classical.1nf.yaml) | `1NF` | Atomic Domain First Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.1nf.md) • [SVG](normal_forms/nf.classical.1nf.svg) |
| [`nf.classical.2nf`](normal_forms/nf.classical.2nf.yaml) | `2NF` | Full Functional Dependency Second Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.2nf.md) • [SVG](normal_forms/nf.classical.2nf.svg) |
| [`nf.classical.3nf`](normal_forms/nf.classical.3nf.yaml) | `3NF` | Third Normal Form | `shape` | `active` | established | executable | [Wiki](normal_forms/nf.classical.3nf.md) • [SVG](normal_forms/nf.classical.3nf.svg) |
| [`nf.classical.4nf`](normal_forms/nf.classical.4nf.yaml) | `4NF` | Multivalued Dependency Fourth Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.4nf.md) • [SVG](normal_forms/nf.classical.4nf.svg) |
| [`nf.classical.5nf`](normal_forms/nf.classical.5nf.yaml) | `5NF` | Project-Join Normal Form / Fifth Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.5nf.md) • [SVG](normal_forms/nf.classical.5nf.svg) |
| [`nf.classical.6nf`](normal_forms/nf.classical.6nf.yaml) | `6NF` | Sixth Normal Form | `shape` | `active` | established | executable | [Wiki](normal_forms/nf.classical.6nf.md) • [SVG](normal_forms/nf.classical.6nf.svg) |
| [`nf.classical.bcnf`](normal_forms/nf.classical.bcnf.yaml) | `BCNF` | Boyce-Codd Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.bcnf.md) • [SVG](normal_forms/nf.classical.bcnf.svg) |
| [`nf.classical.dknf`](normal_forms/nf.classical.dknf.yaml) | `DKNF` | Domain-Key Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.dknf.md) • [SVG](normal_forms/nf.classical.dknf.svg) |
| [`nf.classical.eknf`](normal_forms/nf.classical.eknf.yaml) | `EKNF` | Elementary Key Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.eknf.md) • [SVG](normal_forms/nf.classical.eknf.svg) |
| [`nf.classical.etnf`](normal_forms/nf.classical.etnf.yaml) | `ETNF` | Essential Tuple Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.etnf.md) • [SVG](normal_forms/nf.classical.etnf.svg) |
| [`nf.classical.rfnf`](normal_forms/nf.classical.rfnf.yaml) | `RFNF` | Redundancy-Free Normal Form / Key-Component Normal Form | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.rfnf.md) • [SVG](normal_forms/nf.classical.rfnf.svg) |
| [`nf.classical.sknf`](normal_forms/nf.classical.sknf.yaml) | `SKNF` | Superkey Normal Form / Fifth Normal Form Restricted | `shape` | `active` | established | absent | [Wiki](normal_forms/nf.classical.sknf.md) • [SVG](normal_forms/nf.classical.sknf.svg) |
| [`nf.ddc.context_boundary`](normal_forms/nf.ddc.context_boundary.yaml) | `CBNF` | Context Boundary Normal Form | `topology` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.context_boundary.md) • [SVG](normal_forms/nf.ddc.context_boundary.svg) |
| [`nf.ddc.dual_witness`](normal_forms/nf.ddc.dual_witness.yaml) | `DWNF` | Dual Witness Normal Form | `evidence` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.dual_witness.md) • [SVG](normal_forms/nf.ddc.dual_witness.svg) |
| [`nf.ddc.hodge_canonical`](normal_forms/nf.ddc.hodge_canonical.yaml) | `HCNF` | Hodge Canonical Normal Form | `shape` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.hodge_canonical.md) • [SVG](normal_forms/nf.ddc.hodge_canonical.svg) |
| [`nf.ddc.lift_ledger`](normal_forms/nf.ddc.lift_ledger.yaml) | `LNLF` | Lift Ledger Normal Form | `transport` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.lift_ledger.md) • [SVG](normal_forms/nf.ddc.lift_ledger.svg) |
| [`nf.ddc.loss_ledger`](normal_forms/nf.ddc.loss_ledger.yaml) | `LLNF` | Loss Ledger Normal Form | `transport` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.loss_ledger.md) • [SVG](normal_forms/nf.ddc.loss_ledger.svg) |
| [`nf.ddc.refusal_receipt`](normal_forms/nf.ddc.refusal_receipt.yaml) | `RRNF` | Refusal Receipt Normal Form | `evidence` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.refusal_receipt.md) • [SVG](normal_forms/nf.ddc.refusal_receipt.svg) |
| [`nf.ddc.terminal_partition`](normal_forms/nf.ddc.terminal_partition.yaml) | `TPNF` | Terminal Partition Normal Form | `authority` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.terminal_partition.md) • [SVG](normal_forms/nf.ddc.terminal_partition.svg) |
| [`nf.ddc.trace_merkle`](normal_forms/nf.ddc.trace_merkle.yaml) | `TMNF` | Trace Merkle Normal Form | `runtime` | `active` | established | executable | [Wiki](normal_forms/nf.ddc.trace_merkle.md) • [SVG](normal_forms/nf.ddc.trace_merkle.svg) |
| [`nf.experimental.qm_classical`](normal_forms/nf.experimental.qm_classical.yaml) | `QCNF` | Quantum-Classical Experiment Normal Form | `experimental` | `active` | experimental | executable | [Wiki](normal_forms/nf.experimental.qm_classical.md) • [SVG](normal_forms/nf.experimental.qm_classical.svg) |
| [`nf.operational.schema-totality`](normal_forms/nf.operational.schema-totality.yaml) | `SQL-TOTAL` | Declared SQL Key Projection and Candidate Totality Profile | `evidence` | `active` |  |  | [Wiki](normal_forms/nf.operational.schema-totality.md) • [SVG](normal_forms/nf.operational.schema-totality.svg) |
| [`nf.ai.ascnf`](normal_forms/nf.ai.ascnf.yaml) | `ASCNF` | Agent-State Cohomology Normal Form | `experimental` | `draft` | proposed | absent | [Wiki](normal_forms/nf.ai.ascnf.md) • [SVG](normal_forms/nf.ai.ascnf.svg) |
| [`nf.bridge.wir_relvar`](normal_forms/nf.bridge.wir_relvar.yaml) | `WIR-Relvar Bridge` | WIR to Relvar Bridge Contract | `bridge` | `draft` | proposed | absent | [Wiki](normal_forms/nf.bridge.wir_relvar.md) • [SVG](normal_forms/nf.bridge.wir_relvar.svg) |
| [`nf.change.bqnf`](normal_forms/nf.change.bqnf.yaml) | `BQNF` | Boundary-Quotient Normal Form | `change` | `draft` | proposed | absent | [Wiki](normal_forms/nf.change.bqnf.md) • [SVG](normal_forms/nf.change.bqnf.svg) |
| [`nf.classical.0nf`](normal_forms/nf.classical.0nf.yaml) | `0NF` | Raw / Unnormalized Form | `shape` | `draft` | established | executable | [Wiki](normal_forms/nf.classical.0nf.md) • [SVG](normal_forms/nf.classical.0nf.svg) |
| [`nf.classical.nf2`](normal_forms/nf.classical.nf2.yaml) | `NF2` | Non-First Normal Form Nested Relation Form | `shape` | `draft` | proposed | absent | [Wiki](normal_forms/nf.classical.nf2.md) • [SVG](normal_forms/nf.classical.nf2.svg) |
| [`nf.cochain.dhnf`](normal_forms/nf.cochain.dhnf.yaml) | `DHNF` | Discrete Hodge Normal Form | `shape` | `draft` | established | absent | [Wiki](normal_forms/nf.cochain.dhnf.md) • [SVG](normal_forms/nf.cochain.dhnf.svg) |
| [`nf.coda.eqnf`](normal_forms/nf.coda.eqnf.yaml) | `EQNF` | Epistemic Quotient Normal Form | `epistemic` | `draft` | established | executable | [Wiki](normal_forms/nf.coda.eqnf.md) • [SVG](normal_forms/nf.coda.eqnf.svg) |
| [`nf.coda.gbqnf`](normal_forms/nf.coda.gbqnf.yaml) | `GBQNF` | Generalized Boundary-Quotient Normal Form | `change` | `draft` | established | executable | [Wiki](normal_forms/nf.coda.gbqnf.md) • [SVG](normal_forms/nf.coda.gbqnf.svg) |
| [`nf.coda.mur_transport`](normal_forms/nf.coda.mur_transport.yaml) | `coda_mur` | CODA-MUR Representation Transport Contract | `coda` | `draft` | proposed | absent | [Wiki](normal_forms/nf.coda.mur_transport.md) • [SVG](normal_forms/nf.coda.mur_transport.svg) |
| [`nf.coda.tsnf`](normal_forms/nf.coda.tsnf.yaml) | `TSNF` | Topological Simplex Normal Form | `topology` | `draft` | established | executable | [Wiki](normal_forms/nf.coda.tsnf.md) • [SVG](normal_forms/nf.coda.tsnf.svg) |
| [`nf.cohomology.acnf`](normal_forms/nf.cohomology.acnf.yaml) | `ACNF` | Autopoietic Cohomology Normal Form | `experimental` | `deprecated` | proposed | absent | [Wiki](normal_forms/nf.cohomology.acnf.md) • [SVG](normal_forms/nf.cohomology.acnf.svg) |
| [`nf.compilation.cpnf`](normal_forms/nf.compilation.cpnf.yaml) | `CpNF` | Compilation Normal Form | `compilation` | `draft` |  |  | [Wiki](normal_forms/nf.compilation.cpnf.md) • [SVG](normal_forms/nf.compilation.cpnf.svg) |
| [`nf.derivation.aonf`](normal_forms/nf.derivation.aonf.yaml) | `AONF` | Active Obstruction Normal Form | `derivation` | `draft` | established | executable | [Wiki](normal_forms/nf.derivation.aonf.md) • [SVG](normal_forms/nf.derivation.aonf.svg) |
| [`nf.derivation.apnf`](normal_forms/nf.derivation.apnf.yaml) | `APNF` | Constructive Apartness Normal Form | `derivation` | `draft` | established | absent | [Wiki](normal_forms/nf.derivation.apnf.md) • [SVG](normal_forms/nf.derivation.apnf.svg) |
| [`nf.derivation.ignf`](normal_forms/nf.derivation.ignf.yaml) | `IGNF` | Isomorphism Gauge Normal Form | `derivation` | `draft` | established | absent | [Wiki](normal_forms/nf.derivation.ignf.md) • [SVG](normal_forms/nf.derivation.ignf.svg) |
| [`nf.derivation.irnf`](normal_forms/nf.derivation.irnf.yaml) | `IRNF` | Integer Ray Normal Form | `derivation` | `draft` | established | absent | [Wiki](normal_forms/nf.derivation.irnf.md) • [SVG](normal_forms/nf.derivation.irnf.svg) |
| [`nf.derivation.lsnf`](normal_forms/nf.derivation.lsnf.yaml) | `LSNF` | Lawful Skeletal Filtration Normal Form | `derivation` | `draft` | established | absent | [Wiki](normal_forms/nf.derivation.lsnf.md) • [SVG](normal_forms/nf.derivation.lsnf.svg) |
| [`nf.derivation.obnf`](normal_forms/nf.derivation.obnf.yaml) | `OBNF` | Obstruction Relativization Normal Form | `derivation` | `draft` | established | executable | [Wiki](normal_forms/nf.derivation.obnf.md) • [SVG](normal_forms/nf.derivation.obnf.svg) |
| [`nf.derivation.pdnf`](normal_forms/nf.derivation.pdnf.yaml) | `PDNF` | Primitive Difference Normal Form | `derivation` | `draft` | established | executable | [Wiki](normal_forms/nf.derivation.pdnf.md) • [SVG](normal_forms/nf.derivation.pdnf.svg) |
| [`nf.derivation.rpnf`](normal_forms/nf.derivation.rpnf.yaml) | `RPNF` | Replay Provenance Normal Form | `derivation` | `draft` | established | executable | [Wiki](normal_forms/nf.derivation.rpnf.md) • [SVG](normal_forms/nf.derivation.rpnf.svg) |
| [`nf.derivation.scnf`](normal_forms/nf.derivation.scnf.yaml) | `SCNF` | Separation Cost Normal Form | `derivation` | `draft` | established | executable | [Wiki](normal_forms/nf.derivation.scnf.md) • [SVG](normal_forms/nf.derivation.scnf.svg) |
| [`nf.derivation.sernf`](normal_forms/nf.derivation.sernf.yaml) | `SERNF` | Split Extension-Retraction Normal Form | `derivation` | `draft` | established | executable | [Wiki](normal_forms/nf.derivation.sernf.md) • [SVG](normal_forms/nf.derivation.sernf.svg) |
| [`nf.epistemic.authority`](normal_forms/nf.epistemic.authority.yaml) | `ANF` | Authority Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.authority.md) • [SVG](normal_forms/nf.epistemic.authority.svg) |
| [`nf.epistemic.cnf`](normal_forms/nf.epistemic.cnf.yaml) | `CNF` | Context Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.cnf.md) • [SVG](normal_forms/nf.epistemic.cnf.svg) |
| [`nf.epistemic.efnf`](normal_forms/nf.epistemic.efnf.yaml) | `EFNF` | Endogenous Fidelity Normal Form | `epistemic` | `draft` | established | absent | [Wiki](normal_forms/nf.epistemic.efnf.md) • [SVG](normal_forms/nf.epistemic.efnf.svg) |
| [`nf.epistemic.enf`](normal_forms/nf.epistemic.enf.yaml) | `ENF` | Epistemic Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.enf.md) • [SVG](normal_forms/nf.epistemic.enf.svg) |
| [`nf.epistemic.freshness`](normal_forms/nf.epistemic.freshness.yaml) | `FNF` | Freshness Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.freshness.md) • [SVG](normal_forms/nf.epistemic.freshness.svg) |
| [`nf.epistemic.location`](normal_forms/nf.epistemic.location.yaml) | `LNF` | Location Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.location.md) • [SVG](normal_forms/nf.epistemic.location.svg) |
| [`nf.epistemic.nar_nf`](normal_forms/nf.epistemic.nar_nf.yaml) | `NAR-NF` | Non-Authoritative Realization Normal Form | `epistemic` | `draft` | established | executable | [Wiki](normal_forms/nf.epistemic.nar_nf.md) • [SVG](normal_forms/nf.epistemic.nar_nf.svg) |
| [`nf.epistemic.observer`](normal_forms/nf.epistemic.observer.yaml) | `ObsNF` | Observer Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.observer.md) • [SVG](normal_forms/nf.epistemic.observer.svg) |
| [`nf.epistemic.odnf`](normal_forms/nf.epistemic.odnf.yaml) | `ODNF` | Observer Distinguishability Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.odnf.md) • [SVG](normal_forms/nf.epistemic.odnf.svg) |
| [`nf.epistemic.onf`](normal_forms/nf.epistemic.onf.yaml) | `ONF` | Orchestration Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.onf.md) • [SVG](normal_forms/nf.epistemic.onf.svg) |
| [`nf.epistemic.pvnf`](normal_forms/nf.epistemic.pvnf.yaml) | `PvNF` | Provenance Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.pvnf.md) • [SVG](normal_forms/nf.epistemic.pvnf.svg) |
| [`nf.epistemic.replica`](normal_forms/nf.epistemic.replica.yaml) | `RNF` | Replica Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.replica.md) • [SVG](normal_forms/nf.epistemic.replica.svg) |
| [`nf.epistemic.snnf`](normal_forms/nf.epistemic.snnf.yaml) | `SnNF` | Stripe Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.snnf.md) • [SVG](normal_forms/nf.epistemic.snnf.svg) |
| [`nf.epistemic.state`](normal_forms/nf.epistemic.state.yaml) | `StNF` | State Normal Form | `epistemic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.epistemic.state.md) • [SVG](normal_forms/nf.epistemic.state.svg) |
| [`nf.evidence.cdc`](normal_forms/nf.evidence.cdc.yaml) | `CDCEF` | CDC Evidence Form | `evidence` | `draft` | proposed | absent | [Wiki](normal_forms/nf.evidence.cdc.md) • [SVG](normal_forms/nf.evidence.cdc.svg) |
| [`nf.evidence.certificate`](normal_forms/nf.evidence.certificate.yaml) | `CertF` | Certificate Form | `evidence` | `draft` | proposed | absent | [Wiki](normal_forms/nf.evidence.certificate.md) • [SVG](normal_forms/nf.evidence.certificate.svg) |
| [`nf.evidence.ddanf`](normal_forms/nf.evidence.ddanf.yaml) | `DDANF` | Deterministic Data-Flow Architecture Normal Form | `evidence` | `draft` | proposed | absent | [Wiki](normal_forms/nf.evidence.ddanf.md) • [SVG](normal_forms/nf.evidence.ddanf.svg) |
| [`nf.evidence.loss_ledger`](normal_forms/nf.evidence.loss_ledger.yaml) | `LLF` | Loss Ledger Form | `evidence` | `draft` | proposed | absent | [Wiki](normal_forms/nf.evidence.loss_ledger.md) • [SVG](normal_forms/nf.evidence.loss_ledger.svg) |
| [`nf.evidence.provenance`](normal_forms/nf.evidence.provenance.yaml) | `ProvF` | Provenance Form | `evidence` | `draft` | proposed | absent | [Wiki](normal_forms/nf.evidence.provenance.md) • [SVG](normal_forms/nf.evidence.provenance.svg) |
| [`nf.experimental.7nf`](normal_forms/nf.experimental.7nf.yaml) | `7NF` | Observer-Separable Fact Normal Form | `experimental` | `draft` | experimental | absent | [Wiki](normal_forms/nf.experimental.7nf.md) • [SVG](normal_forms/nf.experimental.7nf.svg) |
| [`nf.experimental.bell_contextuality`](normal_forms/nf.experimental.bell_contextuality.yaml) | `BellCNF` | Bell Contextuality Observer Contract | `experimental` | `draft` | experimental | absent | [Wiki](normal_forms/nf.experimental.bell_contextuality.md) • [SVG](normal_forms/nf.experimental.bell_contextuality.svg) |
| [`nf.experimental.gauge`](normal_forms/nf.experimental.gauge.yaml) | `XGauge` | Gauge Experimental Extension | `experimental` | `draft` | experimental | absent | [Wiki](normal_forms/nf.experimental.gauge.md) • [SVG](normal_forms/nf.experimental.gauge.svg) |
| [`nf.experimental.quantum_observer_ontology`](normal_forms/nf.experimental.quantum_observer_ontology.yaml) | `QONF` | Quantum Observer-Ontology Contract | `experimental` | `draft` | experimental | absent | [Wiki](normal_forms/nf.experimental.quantum_observer_ontology.md) • [SVG](normal_forms/nf.experimental.quantum_observer_ontology.svg) |
| [`nf.fsp.bssnf`](normal_forms/nf.fsp.bssnf.yaml) | `BSS-NF` | Binary Sign-Switching Normal Form | `representation` | `draft` | proposed | absent | [Wiki](normal_forms/nf.fsp.bssnf.md) • [SVG](normal_forms/nf.fsp.bssnf.svg) |
| [`nf.fsp.micnf`](normal_forms/nf.fsp.micnf.yaml) | `MIC-NF` | Meron Involutive Cancellation Normal Form | `representation` | `draft` | proposed | absent | [Wiki](normal_forms/nf.fsp.micnf.md) • [SVG](normal_forms/nf.fsp.micnf.svg) |
| [`nf.logic.qanf`](normal_forms/nf.logic.qanf.yaml) | `QANF` | Quantifier Alternation Normal Form | `experimental` | `draft` | proposed | absent | [Wiki](normal_forms/nf.logic.qanf.md) • [SVG](normal_forms/nf.logic.qanf.svg) |
| [`nf.motion.flow_control`](normal_forms/nf.motion.flow_control.yaml) | `FCNF` | Flow Control Normal Form | `motion` | `draft` | proposed | absent | [Wiki](normal_forms/nf.motion.flow_control.md) • [SVG](normal_forms/nf.motion.flow_control.svg) |
| [`nf.motion.horizon_emission`](normal_forms/nf.motion.horizon_emission.yaml) | `HENF` | Horizon Emission Normal Form | `motion` | `draft` | proposed | absent | [Wiki](normal_forms/nf.motion.horizon_emission.md) • [SVG](normal_forms/nf.motion.horizon_emission.svg) |
| [`nf.motion.locality_lrb`](normal_forms/nf.motion.locality_lrb.yaml) | `LRBNF` | Lieb-Robinson Locality Normal Form | `motion` | `draft` | proposed | absent | [Wiki](normal_forms/nf.motion.locality_lrb.md) • [SVG](normal_forms/nf.motion.locality_lrb.svg) |
| [`nf.mssn.mssnf`](normal_forms/nf.mssn.mssnf.yaml) | `MSSNF` | Minimal Symbol System Normal Form | `shape` | `draft` | proposed | executable | [Wiki](normal_forms/nf.mssn.mssnf.md) • [SVG](normal_forms/nf.mssn.mssnf.svg) |
| [`nf.mssn.bqnf`](normal_forms/nf.mssn.bqnf.yaml) | `MSSN-BQNF` | MSS-N Boundary-Quotient Normal Form | `change` | `draft` | proposed | executable | [Wiki](normal_forms/nf.mssn.bqnf.md) • [SVG](normal_forms/nf.mssn.bqnf.svg) |
| [`nf.ontology.ainf`](normal_forms/nf.ontology.ainf.yaml) | `AINF` | Adjoint-Invariant Normal Form | `derivation` | `draft` | proposed | absent | [Wiki](normal_forms/nf.ontology.ainf.md) • [SVG](normal_forms/nf.ontology.ainf.svg) |
| [`nf.pfp.pfnf`](normal_forms/nf.pfp.pfnf.yaml) | `PFNF` | Proposal Fidelity Normal Form | `coda` | `draft` | established | executable | [Wiki](normal_forms/nf.pfp.pfnf.md) • [SVG](normal_forms/nf.pfp.pfnf.svg) |
| [`nf.physics.bianchi_regge`](normal_forms/nf.physics.bianchi_regge.yaml) | `RBNF` | Regge-Bianchi Normal Form (arXiv:1904.01966 Recovery) | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.bianchi_regge.md) • [SVG](normal_forms/nf.physics.bianchi_regge.svg) |
| [`nf.physics.bqnf_fsign`](normal_forms/nf.physics.bqnf_fsign.yaml) | `BQNF-FSIGN` | Fermion Sign Problem Boundary-Quotient Normal Form | `representation` | `draft` | experimental | executable | [Wiki](normal_forms/nf.physics.bqnf_fsign.md) • [SVG](normal_forms/nf.physics.bqnf_fsign.svg) |
| [`nf.physics.bqnf_regge`](normal_forms/nf.physics.bqnf_regge.yaml) | `BQNF-REGGE` | Boundary-Quotient Normal Form for Regge Geometrodynamics | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.bqnf_regge.md) • [SVG](normal_forms/nf.physics.bqnf_regge.svg) |
| [`nf.physics.cdt_fermion_sign`](normal_forms/nf.physics.cdt_fermion_sign.yaml) | `CDT-FSIGN-NF` | 4D CDT Fermionic Grassmann Path Integrals & BQNF Sign Normal Form | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.cdt_fermion_sign.md) • [SVG](normal_forms/nf.physics.cdt_fermion_sign.svg) |
| [`nf.physics.cdt_kd_doubling`](normal_forms/nf.physics.cdt_kd_doubling.yaml) | `CDT-KD-DOUBLING-NF` | 4D CDT Kähler-Dirac Fermion Doubling Resolution & Topological Spin Normal Form | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.cdt_kd_doubling.md) • [SVG](normal_forms/nf.physics.cdt_kd_doubling.svg) |
| [`nf.physics.cdt_matter_coupling`](normal_forms/nf.physics.cdt_matter_coupling.yaml) | `CDT-MATTER-NF` | CDT Dynamical Matter Field & Lattice Gauge Coupling Normal Form | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.cdt_matter_coupling.md) • [SVG](normal_forms/nf.physics.cdt_matter_coupling.svg) |
| [`nf.physics.cdt_overlap_fermions`](normal_forms/nf.physics.cdt_overlap_fermions.yaml) | `CDT-OVERLAP-NF` | 4D CDT Ginsparg-Wilson & Overlap Dirac Operator Normal Form | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.cdt_overlap_fermions.md) • [SVG](normal_forms/nf.physics.cdt_overlap_fermions.svg) |
| [`nf.physics.cdt_spectral_dimension`](normal_forms/nf.physics.cdt_spectral_dimension.yaml) | `CDT-SPEC-NF` | CDT Spectral Dimension & Dynamical Dimensional Reduction Normal Form | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.cdt_spectral_dimension.md) • [SVG](normal_forms/nf.physics.cdt_spectral_dimension.svg) |
| [`nf.physics.cdt_susy_witten`](normal_forms/nf.physics.cdt_susy_witten.yaml) | `CDT-SUSY-WITTEN-NF` | 4D CDT Supersymmetric Topological Witten Index, Nicolai Map & Super-WDW Normal Form | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.cdt_susy_witten.md) • [SVG](normal_forms/nf.physics.cdt_susy_witten.svg) |
| [`nf.physics.cdt_topological_charge`](normal_forms/nf.physics.cdt_topological_charge.yaml) | `CDT-TOPO-CHARGE-NF` | 4D CDT Topological Charge Fluctuations & Instanton Susceptibility Normal Form | `physics` | `draft` | admitted | absent | [Wiki](normal_forms/nf.physics.cdt_topological_charge.md) • [SVG](normal_forms/nf.physics.cdt_topological_charge.svg) |
| [`nf.physics.cdt_wick_mc`](normal_forms/nf.physics.cdt_wick_mc.yaml) | `CDT-WMC-NF` | Wick-Rotated Lorentzian CDT Monte Carlo Statistical Weight Sampler Contract | `physics` | `draft` | experimental | absent | [Wiki](normal_forms/nf.physics.cdt_wick_mc.md) • [SVG](normal_forms/nf.physics.cdt_wick_mc.svg) |
| [`nf.physics.cdt_zolotarev_overlap`](normal_forms/nf.physics.cdt_zolotarev_overlap.yaml) | `CDT-ZOLOTAREV-NF` | 4D CDT Rational Zolotarev & Deflated Overlap Dirac Operator Contract | `physics` | `draft` | established | absent | [Wiki](normal_forms/nf.physics.cdt_zolotarev_overlap.md) • [SVG](normal_forms/nf.physics.cdt_zolotarev_overlap.svg) |
| [`nf.physics.dfnf`](normal_forms/nf.physics.dfnf.yaml) | `DFNF` | Dressing Field Normal Form | `physics` | `draft` | experimental | executable | [Wiki](normal_forms/nf.physics.dfnf.md) • [SVG](normal_forms/nf.physics.dfnf.svg) |
| [`nf.physics.l1_constraint_closure`](normal_forms/nf.physics.l1_constraint_closure.yaml) | `L1CCNF` | L1 Constraint Closure and Duality Normal Form | `physics` | `draft` | experimental | absent | [Wiki](normal_forms/nf.physics.l1_constraint_closure.md) • [SVG](normal_forms/nf.physics.l1_constraint_closure.svg) |
| [`nf.physics.lorentzian_cdt`](normal_forms/nf.physics.lorentzian_cdt.yaml) | `LCNF` | 4D Lorentzian Regge Causal Triangulation Normal Form | `physics` | `draft` | established | absent | [Wiki](normal_forms/nf.physics.lorentzian_cdt.md) • [SVG](normal_forms/nf.physics.lorentzian_cdt.svg) |
| [`nf.physics.pachner_lp_scaling`](normal_forms/nf.physics.pachner_lp_scaling.yaml) | `L1PSNF` | 4D Pachner Moves and Joint LP Scaling Normal Form | `physics` | `draft` | experimental | absent | [Wiki](normal_forms/nf.physics.pachner_lp_scaling.md) • [SVG](normal_forms/nf.physics.pachner_lp_scaling.svg) |
| [`nf.physics.pwnf`](normal_forms/nf.physics.pwnf.yaml) | `PWNF` | Page-Wootters Relational Clock Normal Form | `physics` | `draft` | established | absent | [Wiki](normal_forms/nf.physics.pwnf.md) • [SVG](normal_forms/nf.physics.pwnf.svg) |
| [`nf.physics.rcnf`](normal_forms/nf.physics.rcnf.yaml) | `RCNF` | Regge Calculus Normal Form | `physics` | `draft` | established | absent | [Wiki](normal_forms/nf.physics.rcnf.md) • [SVG](normal_forms/nf.physics.rcnf.svg) |
| [`nf.physics.rpcnf`](normal_forms/nf.physics.rpcnf.yaml) | `RPCNF` | Relational Point Coincidence Normal Form | `physics` | `draft` | experimental | executable | [Wiki](normal_forms/nf.physics.rpcnf.md) • [SVG](normal_forms/nf.physics.rpcnf.svg) |
| [`nf.physics.schlafli_nf`](normal_forms/nf.physics.schlafli_nf.yaml) | `SIDNF` | Schläfli Differential Identity Normal Form | `physics` | `draft` | established | absent | [Wiki](normal_forms/nf.physics.schlafli_nf.md) • [SVG](normal_forms/nf.physics.schlafli_nf.svg) |
| [`nf.physics.wdwnf`](normal_forms/nf.physics.wdwnf.yaml) | `WDWNF` | Wheeler-DeWitt Constraint and Kernel Normal Form | `physics` | `draft` | established | absent | [Wiki](normal_forms/nf.physics.wdwnf.md) • [SVG](normal_forms/nf.physics.wdwnf.svg) |
| [`nf.query.spja`](normal_forms/nf.query.spja.yaml) | `SPJA` | Selection Projection Join Aggregate Form | `query` | `draft` | proposed | executable | [Wiki](normal_forms/nf.query.spja.md) • [SVG](normal_forms/nf.query.spja.svg) |
| [`nf.recursion.asrf`](normal_forms/nf.recursion.asrf.yaml) | `ASRF` | Autopoietic Self-Reference Refusal Form | `recursion` | `draft` | proposed | absent | [Wiki](normal_forms/nf.recursion.asrf.md) • [SVG](normal_forms/nf.recursion.asrf.svg) |
| [`nf.relativistic.lightcone`](normal_forms/nf.relativistic.lightcone.yaml) | `LCNF` | Light-Cone Causality Normal Form | `relativistic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.relativistic.lightcone.md) • [SVG](normal_forms/nf.relativistic.lightcone.svg) |
| [`nf.relativistic.time_sync`](normal_forms/nf.relativistic.time_sync.yaml) | `CSNF` | Clock-Synchronization Normal Form | `relativistic` | `draft` | proposed | absent | [Wiki](normal_forms/nf.relativistic.time_sync.md) • [SVG](normal_forms/nf.relativistic.time_sync.svg) |
| [`nf.representation.dbcnf`](normal_forms/nf.representation.dbcnf.yaml) | `DBCNF` | De Bruijn Cyclic Normal Form | `representation` | `draft` | established | absent | [Wiki](normal_forms/nf.representation.dbcnf.md) • [SVG](normal_forms/nf.representation.dbcnf.svg) |
| [`nf.representation.gnf`](normal_forms/nf.representation.gnf.yaml) | `GNF` | Gauge Normal Form | `transport` | `draft` | proposed | absent | [Wiki](normal_forms/nf.representation.gnf.md) • [SVG](normal_forms/nf.representation.gnf.svg) |
| [`nf.representation.tbnf`](normal_forms/nf.representation.tbnf.yaml) | `TBNF` | Token-Bounded Normal Form | `representation` | `draft` | proposed | absent | [Wiki](normal_forms/nf.representation.tbnf.md) • [SVG](normal_forms/nf.representation.tbnf.svg) |
| [`nf.runtime.mtnf`](normal_forms/nf.runtime.mtnf.yaml) | `MTNF` | Mazurkiewicz Trace Normal Form | `runtime` | `draft` | established | absent | [Wiki](normal_forms/nf.runtime.mtnf.md) • [SVG](normal_forms/nf.runtime.mtnf.svg) |
| [`nf.runtime.zfnf`](normal_forms/nf.runtime.zfnf.yaml) | `ZFNF` | Zero-Float Rational Normal Form | `runtime` | `draft` | established | executable | [Wiki](normal_forms/nf.runtime.zfnf.md) • [SVG](normal_forms/nf.runtime.zfnf.svg) |
| [`nf.security.efnf`](normal_forms/nf.security.efnf.yaml) | `EFNF` | Epistemic-Fibration Normal Form | `security` | `draft` | proposed | executable | [Wiki](normal_forms/nf.security.efnf.md) • [SVG](normal_forms/nf.security.efnf.svg) |
| [`nf.wdp.wdnf`](normal_forms/nf.wdp.wdnf.yaml) | `WDNF` | Witnessed Difference Normal Form | `derivation` | `draft` | established | executable | [Wiki](normal_forms/nf.wdp.wdnf.md) • [SVG](normal_forms/nf.wdp.wdnf.svg) |

---

## 7. Epistemic Claim Hygiene Quadrant

1. **What it supports:**
   - Supports machine validation of 112 declarative normal-form contracts against `standard.yaml`, executable SQLite/Python evaluation of relational decompositions (`0NF`–`6NF`, `BCNF`), `BQNF` incremental CDC repair, `CODA_MUR` representation transport with loss ledgers, observer-relative freshness posets, and discrete Hodge/rational duality witnesses in this repository's model.
2. **What it does not support:**
   - Does not confer operational authority (`AuthorityEffect: None`, `certified_implies_authorized: false`).
   - Does not claim that mathematical toy models or finite simplicial complexes constitute empirical physical evidence or replace production distributed consensus.
3. **The narrowest defensible claim:**
   - Every contract in `normal_forms/` satisfies the syntactic structure checked by `python -m normal_forms.catalog`, maps its local outcomes to canonical terminals, and is documented with an explicit Four-Pillar Quadrilateral and visual SVG diagram.
4. **The next test needed:**
   - Multi-node distributed benchmark replaying production PostgreSQL/MySQL logical replication WAL streams across concurrent observer poset tenants and diamond `CODA_MUR` representation DAGs.

---

## License

Released under the [MIT License](LICENSE).
