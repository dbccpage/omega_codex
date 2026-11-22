# Claim Ledger · Stage 10 · Normal Forms (1NF–6NF/BCNF/DKNF/BQNF) Rust Port & Retirement

- **Folder Path**: `dag/derivations/10_snf_retirement/`
- **Place in the Derivation**: Rung 4–5 (Relational & quantum normal forms, BQNF slice exactness, and Python-to-Rust retirement receipts)
- **Canonical Reading Entry**: [`dag/derivations/10_snf_retirement/source_file_receipts.md`](source_file_receipts.md)
- **Naming Rule**: Descriptive snake_case dossier or register filename (for example, `PLAN.md` in `10_snf_retirement`), with node-specific files following `der_<id>_<subject_slug>.md` and verification artifacts stored under `evidence/` or `receipts/`. (concrete example: `PLAN.md`)
- **Primary DAG Claims Covered**: 89 (`DERIVED`: 19, `OWED`: 70; status details: `DISCHARGED_PROOF_OBLIGATION`: 11, `LEAN4_AND_RUST_VERIFIED`: 13, `OPEN_PROOF_OBLIGATION`: 59, `RUST_VERIFIED`: 6)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 20 |
| `fixture` | 8 |
| `receipt` | 4 |
| `source_material` | 122 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 154 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/10_snf_retirement/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `OWE-7000` · Open 1NF obligation on set semantics and domain admissibility

- **Code**: `SNF-M1-1NF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.1nf declares obligation 1nf.set_semantics_and_domain_admissibility with declared status theorem_shaped. A 1NF relvar is a set of tuples over the declared scalar domains, with identity given by a candidate key. Domain scalarity is the schema's operator declaration. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7000 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10051` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The contract evaluator replays the 0NF to 1NF normalization of nf.classical.1nf against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.1nf declares obligation 1nf.set_semantics_and_domain_admissibility with declared status theorem_shaped. A 1NF relvar is a set of tuples over the declared scalar domains, with identity given by a candidate key. Domain scalarity is the schema's operator declaration. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7001` · Open 2NF obligation on partial dependency elimination

- **Code**: `SNF-M1-2NF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.2nf declares obligation 2nf.partial_dependency_elimination with declared status theorem_shaped. Membership is first normal form plus the absence of a non-prime attribute that depends on a proper subset of a candidate key. The Heath split on that dependency is lossless. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7001 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.2nf declares obligation 2nf.partial_dependency_elimination with declared status theorem_shaped. Membership is first normal form plus the absence of a non-prime attribute that depends on a proper subset of a candidate key. The Heath split on that dependency is lossless. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7002` · Open 3NF obligation on Zaniolo membership

- **Code**: `SNF-M1-3NF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.3nf declares obligation 3nf.zaniolo_membership with declared status theorem_shaped. Under functional dependencies, Codd's transitive-dependence condition and Zaniolo's superkey-or-prime condition define the same schemas. The Lean checker is_3nf_compliant implements the second condition on a caller-supplied list of non-trivial dependencies. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7002 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.3nf declares obligation 3nf.zaniolo_membership with declared status theorem_shaped. Under functional dependencies, Codd's transitive-dependence condition and Zaniolo's superkey-or-prime condition define the same schemas. The Lean checker is_3nf_compliant implements the second condition on a caller-supplied list of non-trivial dependencies. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7003` · Open 4NF obligation on multivalued dependency splits

- **Code**: `SNF-M1-4NF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.4nf declares obligation 4nf.fagin_multivalued_dependency_theorem with declared status theorem_shaped. Every non-trivial multivalued dependency has a superkey determinant. The Fagin split on a violating multivalued dependency is lossless. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7003 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10053` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The relational port replays the 4NF checks and the multivalued dependency chase against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.4nf declares obligation 4nf.fagin_multivalued_dependency_theorem with declared status theorem_shaped. Every non-trivial multivalued dependency has a superkey determinant. The Fagin split on a violating multivalued dependency is lossless. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7004` · Open 5NF obligation on project-join membership

- **Code**: `SNF-M1-5NF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.5nf declares obligation 5nf.fagin_project_join_theorem with declared status theorem_shaped. Fifth normal form means every non-trivial join dependency implied by the constraints is logically implied by the candidate keys. The superkey component screen defines SKNF and is strictly weaker than 5NF. Constraints that are not join dependencies remain the subject of domain-key normal form. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7004 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10051` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The contract evaluator replays the 5NF project-join integrity check of nf.classical.5nf against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.5nf declares obligation 5nf.fagin_project_join_theorem with declared status theorem_shaped. Fifth normal form means every non-trivial join dependency implied by the constraints is logically implied by the candidate keys. The superkey component screen defines SKNF and is strictly weaker than 5NF. Constraints that are not join dependencies remain the subject of domain-key normal form. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7005` · Open 6NF obligation on trivial join dependencies

- **Code**: `SNF-M1-6NF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.6nf declares obligation 6nf.trivial_jd_characterization with declared status theorem_shaped. A relvar is in sixth normal form when every join dependency it satisfies is trivial. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7005 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.6nf declares obligation 6nf.trivial_jd_characterization with declared status theorem_shaped. A relvar is in sixth normal form when every join dependency it satisfies is trivial. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7006` · Open BCNF obligation on the superkey determinant condition

- **Code**: `SNF-M1-BCNF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.bcnf declares obligation bcnf.functional_dependency_superkey_condition with declared status theorem_shaped. Every non-trivial functional dependency has a superkey determinant. The source Lean theorem bcnf_implies_3nf, recorded open as OWE-4378, shows that a list passing the Boyce-Codd checker also passes the third-normal-form checker. Dependency preservation across a decomposition is a separate obligation and can fail. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7006 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10053` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The relational port replays the BCNF superkey checks against pinned Python outputs; this does not discharge the obligation.*
  - `OWE-4378` (`OWED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *OWE-4378 records the source Lean theorem bcnf_implies_3nf that this contract cites.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.bcnf declares obligation bcnf.functional_dependency_superkey_condition with declared status theorem_shaped. Every non-trivial functional dependency has a superkey determinant. The source Lean theorem bcnf_implies_3nf, recorded open as OWE-4378, shows that a list passing the Boyce-Codd checker also passes the third-normal-form checker. Dependency preservation across a decomposition is a separate obligation and can fail. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7007` · Open DKNF obligation on domain and key constraints

- **Code**: `SNF-M1-DKNF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.dknf declares obligation dknf.fagin_ultimate_normal_form with declared status theorem_shaped. Fagin's theorem: a schema in which every constraint follows from domains and keys has no insertion or deletion anomaly expressible by those constraints. Membership for an arbitrary constraint language is not a decision procedure. The source table's enclosure phrase names this consequence relation, not an algorithm that always produces the form. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7007 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.dknf declares obligation dknf.fagin_ultimate_normal_form with declared status theorem_shaped. Fagin's theorem: a schema in which every constraint follows from domains and keys has no insertion or deletion anomaly expressible by those constraints. Membership for an arbitrary constraint language is not a decision procedure. The source table's enclosure phrase names this consequence relation, not an algorithm that always produces the form. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7008` · Open EKNF obligation on subsumption of 3NF

- **Code**: `SNF-M1-EKNF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.eknf declares obligation eknf.subsumption_of_3nf with declared status theorem_shaped. Every relvar in EKNF is in 3NF, and every relvar in BCNF is in EKNF The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7008 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.eknf declares obligation eknf.subsumption_of_3nf with declared status theorem_shaped. Every relvar in EKNF is in 3NF, and every relvar in BCNF is in EKNF The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7009` · Open ETNF obligation on placement between 4NF and 5NF

- **Code**: `SNF-M1-ETNF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.etnf declares obligation etnf.between_4nf_and_5nf with declared status theorem_shaped. For functional and join dependencies, essential tuple normal form holds exactly when every implied non-trivial join dependency has at least one superkey component. Fifth normal form implies this form, and this form implies fourth normal form. Both inclusions are strict in the literature. This tree does not establish those inclusions. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7009 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.etnf declares obligation etnf.between_4nf_and_5nf with declared status theorem_shaped. For functional and join dependencies, essential tuple normal form holds exactly when every implied non-trivial join dependency has at least one superkey component. Fifth normal form implies this form, and this form implies fourth normal form. Both inclusions are strict in the literature. This tree does not establish those inclusions. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7010` · Open NF2 obligation on nest and unnest inverses

- **Code**: `SNF-M1-NF2` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.classical.nf2 declares obligation nf2.nest_unnest_algebraic_isomorphism with declared status theorem_shaped. On partitioned normal form, nest and unnest are inverse. Outside that class, unnest need not be inverted by nest. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7010 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10053` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The relational port replays the nest and unnest cases of partitioned normal form against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.classical.nf2 declares obligation nf2.nest_unnest_algebraic_isomorphism with declared status theorem_shaped. On partitioned normal form, nest and unnest are inverse. Outside that class, unnest need not be inverted by nest. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m1_classical_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7050` · Open NAR-NF obligation on boxed law two

- **Code**: `SNF-M2-NARNF` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.epistemic.nar_nf declares this proof obligation, whitespace collapsed: id narnf.boxed_law_two, status upstream_theorem, ref 002_s_n, section sn.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7050 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.epistemic.nar_nf declares this proof obligation, whitespace collapsed: id narnf.boxed_law_two, status upstream_theorem, ref 002_s_n, section sn.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m2.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m2_epistemic_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7100` · Open AONF obligation on the two-rule at an active obstruction

- **Code**: `SNF-M3-AONF-TWO-RULE` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.two_rule_at_an_active_obstruction, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. With an active obstruction, distinct indices and the first index in bounds, two_rule gives a repair or a proposed singleton extension when repairs are exhausted. Discharged by DER-250.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7100 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-250` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *With an active obstruction, distinct indices and the first index in bounds, two_rule gives a repair or a proposed singleton extension when repairs are exhausted. Discharged by DER-250.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.two_rule_at_an_active_obstruction, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. With an active obstruction, distinct indices and the first index in bounds, two_rule gives a repair or a proposed singleton extension when repairs are exhausted. Discharged by DER-250.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/10_snf_retirement/passage_and_face_matches.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7101` · Open AONF obligation on a proposal that is not execution

- **Code**: `SNF-M3-AONF-PROPOSAL` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.proposal_is_not_execution, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. unlicensed_fixture exhibits proposed extensions after funding, and proposal_not_execution leaves the state unchanged when the license is absent. Discharged by DER-250.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7101 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-250` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *unlicensed_fixture exhibits proposed extensions after funding, and proposal_not_execution leaves the state unchanged when the license is absent. Discharged by DER-250.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.proposal_is_not_execution, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. unlicensed_fixture exhibits proposed extensions after funding, and proposal_not_execution leaves the state unchanged when the license is absent. Discharged by DER-250.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/10_snf_retirement/passage_and_face_matches.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7102` · Open AONF obligation on extension resolution

- **Code**: `SNF-M3-AONF-EXTENSION` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.extension_resolves, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. extension_resolves clears the pair when a live, licensed, funded state executes a valid separating column. Discharged by DER-250.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7102 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-250` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *extension_resolves clears the pair when a live, licensed, funded state executes a valid separating column. Discharged by DER-250.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.extension_resolves, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. extension_resolves clears the pair when a live, licensed, funded state executes a valid separating column. Discharged by DER-250.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/10_snf_retirement/passage_and_face_matches.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7103` · Open AONF obligation on an inert refusal

- **Code**: `SNF-M3-AONF-REFUSAL` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.refusal_inert_terminal_absorbing, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. refusal_object_inert preserves the five object fields, refusal_not_terminal preserves the halt bit, and terminal_absorbing fixes every successor after halt. Discharged by DER-250.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7103 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-250` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *refusal_object_inert preserves the five object fields, refusal_not_terminal preserves the halt bit, and terminal_absorbing fixes every successor after halt. Discharged by DER-250.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.refusal_inert_terminal_absorbing, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimitivePassage.lean. The declaration does not discharge the obligation. refusal_object_inert preserves the five object fields, refusal_not_terminal preserves the halt bit, and terminal_absorbing fixes every successor after halt. Discharged by DER-250.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/10_snf_retirement/passage_and_face_matches.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7104` · Open AONF obligation on a supplied station order

- **Code**: `SNF-M3-AONF-STATION` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.station_order_is_supplied_not_derived, status declared_upstream, ref 19L57G1, section paper/primitive_difference_passage.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7104 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.aonf declares this proof obligation, whitespace collapsed: id aonf.station_order_is_supplied_not_derived, status declared_upstream, ref 19L57G1, section paper/primitive_difference_passage.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7105` · Open APNF obligation on indistinguishability equivalence

- **Code**: `SNF-M3-APNF-EQUIV` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.apnf declares this proof obligation, whitespace collapsed: id apnf.indist_equivalence_theorem, status upstream_theorem, ref https://github.com/dbccpage/19L57G1/blob/f1d56c010e6ba10a3b9418bd7cc5953c067250f2/lean4/Derivation/Apartness.lean, section lean4/Derivation/Apartness.lean. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7105 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.apnf declares this proof obligation, whitespace collapsed: id apnf.indist_equivalence_theorem, status upstream_theorem, ref https://github.com/dbccpage/19L57G1/blob/f1d56c010e6ba10a3b9418bd7cc5953c067250f2/lean4/Derivation/Apartness.lean, section lean4/Derivation/Apartness.lean. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7106` · Open APNF obligation on minimal countermodel exhaustion

- **Code**: `SNF-M3-APNF-EXHAUST` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.apnf declares this proof obligation, whitespace collapsed: id apnf.minimal_countermodel_exhaustion, status finite_computation, ref https://github.com/dbccpage/19L57G1/blob/f1d56c010e6ba10a3b9418bd7cc5953c067250f2/code/derivation/apartness.py, section finite relation-table exhaustion; inspect the source enumeration bound. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7106 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.apnf declares this proof obligation, whitespace collapsed: id apnf.minimal_countermodel_exhaustion, status finite_computation, ref https://github.com/dbccpage/19L57G1/blob/f1d56c010e6ba10a3b9418bd7cc5953c067250f2/code/derivation/apartness.py, section finite relation-table exhaustion; inspect the source enumeration bound. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7107` · Open OBNF obligation on identification as a collision

- **Code**: `SNF-M3-OBNF-COLLIDE` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.obnf declares this proof obligation, whitespace collapsed: id obnf.identification_always_collides, status upstream_theorem, ref 19L57G1, section paper/primitive_difference.md S3. The declaration does not discharge the obligation. Identifying the endpoints of an asserted pair gives a diagonal pair in the pushed relation. Discharged by DER-37107.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7107 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-37107` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *DER-37107 supplies identifying_collision.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.obnf declares this proof obligation, whitespace collapsed: id obnf.identification_always_collides, status upstream_theorem, ref 19L57G1, section paper/primitive_difference.md S3. The declaration does not discharge the obligation. Identifying the endpoints of an asserted pair gives a diagonal pair in the pushed relation. Discharged by DER-37107.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/integration/agent4_grade_one_remainder/manifest.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7108` · Open OBNF obligation on a collision under irreflexivity

- **Code**: `SNF-M3-OBNF-IRREFL` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.obnf declares this proof obligation, whitespace collapsed: id obnf.collision_becomes_obstruction_under_irreflexivity, status upstream_theorem, ref 19L57G1, section paper/primitive_difference.md S3. The declaration does not discharge the obligation. An identifying map sends the asserted pair to a diagonal pair, contradicting irreflexivity of the pushed relation. Discharged by DER-143.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7108 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-143` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *DER-143 supplies obstruction_under_irrefl.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.obnf declares this proof obligation, whitespace collapsed: id obnf.collision_becomes_obstruction_under_irreflexivity, status upstream_theorem, ref 19L57G1, section paper/primitive_difference.md S3. The declaration does not discharge the obligation. An identifying map sends the asserted pair to a diagonal pair, contradicting irreflexivity of the pushed relation. Discharged by DER-143.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/integration/agent4_grade_one_remainder/manifest.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7110` · Open PDNF obligation on a subsingleton with no witness

- **Code**: `SNF-M3-PDNF-SUBSINGLETON` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.no_witness_on_subsingleton, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimDiff.lean. The declaration does not discharge the obligation. An irreflexive relation on a subsingleton has no witnessed pair. Discharged by DER-103.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7110 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-103` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *DER-103 supplies no_witness_on_subsingleton.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.no_witness_on_subsingleton, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimDiff.lean. The declaration does not discharge the obligation. An irreflexive relation on a subsingleton has no witnessed pair. Discharged by DER-103.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/integration/agent4_grade_one_remainder/manifest.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7111` · Open PDNF obligation on two-element realization

- **Code**: `SNF-M3-PDNF-TWO` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.two_element_realization_classification, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimDiff.lean. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7111 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.two_element_realization_classification, status upstream_theorem, ref 19L57G1, section lean4/Derivation/PrimDiff.lean. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7112` · Open PDNF obligation on a Horn axiom lattice

- **Code**: `SNF-M3-PDNF-HORN` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.horn_axiom_lattice_classification, status open_upstream, ref 19L57G1, section S9. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7112 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.horn_axiom_lattice_classification, status open_upstream, ref 19L57G1, section S9. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7113` · Open PDNF obligation on morphism-class initiality

- **Code**: `SNF-M3-PDNF-INITIAL` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.morphism_class_initiality, status open_upstream, ref 19L57G1, section S9. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7113 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.morphism_class_initiality, status open_upstream, ref 19L57G1, section S9. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7114` · Open PDNF obligation on witness types

- **Code**: `SNF-M3-PDNF-WITNESS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.proof_relevant_witness_types, status open_upstream, ref 19L57G1, section S9. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7114 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.pdnf declares this proof obligation, whitespace collapsed: id pdnf.proof_relevant_witness_types, status open_upstream, ref 19L57G1, section S9. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7116` · Open RPNF obligation on presentation distinct from admission

- **Code**: `SNF-M3-RPNF-PRESENT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.rpnf declares this proof obligation, whitespace collapsed: id rpnf.presentation_is_not_admission, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7116 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.rpnf declares this proof obligation, whitespace collapsed: id rpnf.presentation_is_not_admission, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7117` · Open RPNF obligation on an unresolved reading of admission

- **Code**: `SNF-M3-RPNF-READING` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.rpnf declares this proof obligation, whitespace collapsed: id rpnf.reading_of_admission_unresolved, status open_upstream, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7117 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.rpnf declares this proof obligation, whitespace collapsed: id rpnf.reading_of_admission_unresolved, status open_upstream, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7118` · Open SCNF obligation on a first separation of two items

- **Code**: `SNF-M3-SCNF-SEPARATION` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.first_separation_costs_two_items, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7118 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10052` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The SN forms port replays the nf.derivation.scnf fixtures against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.first_separation_costs_two_items, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7119` · Open SCNF obligation on tied item-count minimizers

- **Code**: `SNF-M3-SCNF-TIED` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.item_count_measure_admits_tied_minimizers, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7119 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.item_count_measure_admits_tied_minimizers, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7120` · Open SCNF obligation on a lexicographic measure up to isomorphism

- **Code**: `SNF-M3-SCNF-LEX` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.lexicographic_measure_is_unique_up_to_isomorphism, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7120 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.lexicographic_measure_is_unique_up_to_isomorphism, status upstream_theorem, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7121` · Open SCNF obligation on measures that are declared

- **Code**: `SNF-M3-SCNF-DECLARED` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.measures_are_declared_not_derived, status declared_upstream, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7121 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.scnf declares this proof obligation, whitespace collapsed: id scnf.measures_are_declared_not_derived, status declared_upstream, ref 19L57G1, section paper/paper.md. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7122` · Open SERNF obligation on split retraction identity

- **Code**: `SNF-M3-SERNF-RETRACT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.derivation.sernf declares this proof obligation, whitespace collapsed: id sernf.split_retraction_identity, status upstream_theorem, ref 002_s_n, section grammar/sn.ebnf. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7122 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.derivation.sernf declares this proof obligation, whitespace collapsed: id sernf.split_retraction_identity, status upstream_theorem, ref 002_s_n, section grammar/sn.ebnf. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m3_derivation_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7300` · Open GBQNF obligation on the Stokes nilpotence identity

- **Code**: `SNF-M5-GBQNF-STOKES` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.coda.gbqnf declares this proof obligation, whitespace collapsed: id gbqnf.stokes_nilpotence_identity, status upstream_theorem, ref 19L57G1, section lean4/Derivation/BoundaryCancellation.lean. The declaration does not discharge the obligation. DER-91 states the list-cell form of boundary-of-boundary cancellation in lean4/WitnessedDifference/GeneralBoundaryCancellation.lean; the contract statement stays open here until it is matched to that theorem.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7300 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-91` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *DER-91 states list-cell boundary-of-boundary cancellation in core Lean.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.coda.gbqnf declares this proof obligation, whitespace collapsed: id gbqnf.stokes_nilpotence_identity, status upstream_theorem, ref 19L57G1, section lean4/Derivation/BoundaryCancellation.lean. The declaration does not discharge the obligation. DER-91 states the list-cell form of boundary-of-boundary cancellation in lean4/WitnessedDifference/GeneralBoundaryCancellation.lean; the contract statement stays open here until it is matched to that theorem.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7301` · Open GBQNF obligation on coboundary repair soundness

- **Code**: `SNF-M5-GBQNF-REPAIR` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.coda.gbqnf declares this proof obligation, whitespace collapsed: id gbqnf.coboundary_repair_soundness, status upstream_theorem, ref coda_all_universe/mssn_sn_tower/lean/normal_forms_core.lean, statement An exact defect (omega = d0 alpha) preserves target state invariants under incremental repair. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7301 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.coda.gbqnf declares this proof obligation, whitespace collapsed: id gbqnf.coboundary_repair_soundness, status upstream_theorem, ref coda_all_universe/mssn_sn_tower/lean/normal_forms_core.lean, statement An exact defect (omega = d0 alpha) preserves target state invariants under incremental repair. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7302` · Open MSSN boundary-quotient obligation on nilpotence

- **Code**: `SNF-M5-MSSN-BQNF-NIL` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.mssn.bqnf declares this proof obligation, whitespace collapsed: id mssn.bqnf.nilpotence, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 13.3 (the explicitly declared triangle face). The declaration does not discharge the obligation. d1_d0_of_declared_face gives zero integer circulation on the three arrows of a declared triangle whose endpoints match cyclically. Discharged by DER-10003.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7302 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10003` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *d1_d0_of_declared_face gives zero integer circulation on the three arrows of a declared triangle whose endpoints match cyclically. Discharged by DER-10003.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.mssn.bqnf declares this proof obligation, whitespace collapsed: id mssn.bqnf.nilpotence, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 13.3 (the explicitly declared triangle face). The declaration does not discharge the obligation. d1_d0_of_declared_face gives zero integer circulation on the three arrows of a declared triangle whose endpoints match cyclically. Discharged by DER-10003.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/10_snf_retirement/passage_and_face_matches.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7303` · Open MSSN boundary-quotient obligation on exactness solvability

- **Code**: `SNF-M5-MSSN-BQNF-EXACT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.mssn.bqnf declares this proof obligation, whitespace collapsed: id mssn.bqnf.exactness_solvability, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 13 (finite examples; general exact-solver obligations remain separate). The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7303 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.mssn.bqnf declares this proof obligation, whitespace collapsed: id mssn.bqnf.exactness_solvability, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 13 (finite examples; general exact-solver obligations remain separate). The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7304` · Open MSSN boundary-quotient obligation on an unverified receipt firewall

- **Code**: `SNF-M5-MSSN-BQNF-FIREWALL` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.mssn.bqnf declares this proof obligation, whitespace collapsed: id mssn.bqnf.receipt_unverified_firewall, status theorem_shaped, ref ow/omega_engine_pfp_v0.2/grammar/README.md, section Source and wire boundaries. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7304 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10054` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The composition port replays the unverified certificate example, where a stored verified outcome creates no authority, against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.mssn.bqnf declares this proof obligation, whitespace collapsed: id mssn.bqnf.receipt_unverified_firewall, status theorem_shaped, ref ow/omega_engine_pfp_v0.2/grammar/README.md, section Source and wire boundaries. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7305` · Open EQNF obligation on the claim-hygiene invariant

- **Code**: `SNF-M5-EQNF-HYGIENE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.coda.eqnf declares this proof obligation, whitespace collapsed: id eqnf.claim_hygiene_invariant, status declared_upstream, ref AGENTS.md, section Claim Hygiene Rule. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7305 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.coda.eqnf declares this proof obligation, whitespace collapsed: id eqnf.claim_hygiene_invariant, status declared_upstream, ref AGENTS.md, section Claim Hygiene Rule. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7306` · Open EFNF obligation on a permission-soundness precondition

- **Code**: `SNF-M5-EFNF-PERMISSION` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.security.efnf declares this proof obligation, whitespace collapsed: id efnf.permission_soundness_precondition, status open_proof_obligation, note Independent verification that pi_U correctly implements declared authorization policy. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7306 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.security.efnf declares this proof obligation, whitespace collapsed: id efnf.permission_soundness_precondition, status open_proof_obligation, note Independent verification that pi_U correctly implements declared authorization policy. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7307` · Open EFNF obligation on a typed commutation square

- **Code**: `SNF-M5-EFNF-SQUARE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.security.efnf declares this proof obligation, whitespace collapsed: id efnf.typed_commutation_square, status theorem_shaped, statement pi_{U, t+1} o Delta_t = Delta_{U, t} o pi_{U, t} holds on all valid transitions under verified sound projections. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7307 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.security.efnf declares this proof obligation, whitespace collapsed: id efnf.typed_commutation_square, status theorem_shaped, statement pi_{U, t+1} o Delta_t = Delta_{U, t} o pi_{U, t} holds on all valid transitions under verified sound projections. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7308` · Open schema-totality obligation on semantic fourth through sixth forms

- **Code**: `SNF-M5-SQL-TOTALITY` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.operational.schema-totality declares this proof obligation, whitespace collapsed: id sql_totality.semantic_nf4_nf5_nf6, status open, statement Declare complete semantic domains, MVDs, and JDs before stronger normalization certification.. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7308 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10051` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The schema totality port replays the null-totality fences of nf.operational.schema-totality against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.operational.schema-totality declares this proof obligation, whitespace collapsed: id sql_totality.semantic_nf4_nf5_nf6, status open, statement Declare complete semantic domains, MVDs, and JDs before stronger normalization certification.. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7309` · Open TSNF obligation on the boundary nilpotence identity

- **Code**: `SNF-M5-TSNF-NIL` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.coda.tsnf declares this proof obligation, whitespace collapsed: id tsnf.boundary_nilpotence_identity, status machine_checked, ref coda_all_universe/1_the_tower/2_mathematics/lean4/k_simplex_homology.lean, statement Boundary of boundary vanishes identically on any oriented k-simplex. The declaration does not discharge the obligation. DER-91 states the list-cell form of boundary-of-boundary cancellation in lean4/WitnessedDifference/GeneralBoundaryCancellation.lean; the contract statement stays open here until it is matched to that theorem.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7309 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-91` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *DER-91 states list-cell boundary-of-boundary cancellation in core Lean.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.coda.tsnf declares this proof obligation, whitespace collapsed: id tsnf.boundary_nilpotence_identity, status machine_checked, ref coda_all_universe/1_the_tower/2_mathematics/lean4/k_simplex_homology.lean, statement Boundary of boundary vanishes identically on any oriented k-simplex. The declaration does not discharge the obligation. DER-91 states the list-cell form of boundary-of-boundary cancellation in lean4/WitnessedDifference/GeneralBoundaryCancellation.lean; the contract statement stays open here until it is matched to that theorem.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7310` · Open TSNF obligation on Euler-Poincare invariance

- **Code**: `SNF-M5-TSNF-EULER` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.coda.tsnf declares this proof obligation, whitespace collapsed: id tsnf.euler_poincare_invariance, status open_proof_obligation, ref coda_all_universe/1_the_tower/2_mathematics/lean4/integral_homology_torsion.lean, note Formal proof pending integration into repo NormalFormsCore target. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7310 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.coda.tsnf declares this proof obligation, whitespace collapsed: id tsnf.euler_poincare_invariance, status open_proof_obligation, ref coda_all_universe/1_the_tower/2_mathematics/lean4/integral_homology_torsion.lean, note Formal proof pending integration into repo NormalFormsCore target. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7311` · Open ASCNF obligation on sheaf-gluing exactness

- **Code**: `SNF-M5-ASCNF-GLUING` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.ai.ascnf declares this proof obligation, whitespace collapsed: id ascnf.sheaf_gluing_exactness, status theorem_shaped. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7311 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.ai.ascnf declares this proof obligation, whitespace collapsed: id ascnf.sheaf_gluing_exactness, status theorem_shaped. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7312` · Open BSSNF obligation on holonomy soundness

- **Code**: `SNF-M5-BSSNF-HOLONOMY` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.fsp.bssnf declares this proof obligation, whitespace collapsed: id bssnf.holonomy_soundness, status theorem_shaped, ref ../demos/demo_2/sign_switching.py, section 4. Binary graph switching. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7312 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.fsp.bssnf declares this proof obligation, whitespace collapsed: id bssnf.holonomy_soundness, status theorem_shaped, ref ../demos/demo_2/sign_switching.py, section 4. Binary graph switching. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7313` · Open MICNF obligation on involution-cancellation soundness

- **Code**: `SNF-M5-MICNF-INVOLUTION` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.fsp.micnf declares this proof obligation, whitespace collapsed: id micnf.involution_cancellation_soundness, status theorem_shaped, ref ../demos/demo_2/meron_witness.py, section Meron pairing gate. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7313 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.fsp.micnf declares this proof obligation, whitespace collapsed: id micnf.involution_cancellation_soundness, status theorem_shaped, ref ../demos/demo_2/meron_witness.py, section Meron pairing gate. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7314` · Open MSSN obligation on split-extension retraction

- **Code**: `SNF-M5-MSSN-RETRACT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.split_extension_retraction, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 13.1 (chain-retraction obstruction). The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7314 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.split_extension_retraction, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 13.1 (chain-retraction obstruction). The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7315` · Open MSSN obligation on rent-rule diagonal avoidance

- **Code**: `SNF-M5-MSSN-RENT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.rent_rule_diagonal_avoidance, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 15 (repair obligations; no general diagonal-avoidance theorem claimed). The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7315 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.rent_rule_diagonal_avoidance, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 15 (repair obligations; no general diagonal-avoidance theorem claimed). The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7316` · Open MSSN obligation on syntactic firewall soundness

- **Code**: `SNF-M5-MSSN-FIREWALL` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.syntactic_firewall_soundness, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 14 (grammar recognition and its semantic limits). The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7316 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.syntactic_firewall_soundness, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 14 (grammar recognition and its semantic limits). The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7317` · Open MSSN obligation on radical-void container refusal

- **Code**: `SNF-M5-MSSN-VOID` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.radical_void_container_refusal, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 1 (input distinctions; no object-level void-generation theorem). The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7317 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.mssn.mssnf declares this proof obligation, whitespace collapsed: id mssn.radical_void_container_refusal, status theorem_shaped, ref omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md, section 1 (input distinctions; no object-level void-generation theorem). The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7318` · Open HENF obligation on exterior authority soundness

- **Code**: `SNF-M5-HENF-EXTERIOR` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.motion.horizon_emission declares this proof obligation, whitespace collapsed: id henf.exterior_authority_soundness, statement exterior authority is limited to emitted packets and declared finite lifts, status deferred. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7318 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.motion.horizon_emission declares this proof obligation, whitespace collapsed: id henf.exterior_authority_soundness, statement exterior authority is limited to emitted packets and declared finite lifts, status deferred. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7319` · Open LRBNF obligation on a finite locality bound

- **Code**: `SNF-M5-LRBNF-LOCALITY` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.motion.locality_lrb declares this proof obligation, whitespace collapsed: id lrbnf.finite_locality_bound, statement finite propagation bound is sound for the declared graph metric and dependency radius, status deferred. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7319 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.motion.locality_lrb declares this proof obligation, whitespace collapsed: id lrbnf.finite_locality_bound, statement finite propagation bound is sound for the declared graph metric and dependency radius, status deferred. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7320` · Open ZFNF obligation on zero-float optimality

- **Code**: `SNF-M5-ZFNF-OPTIMAL` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.runtime.zfnf declares this proof obligation, whitespace collapsed: id zfnf.zero_float_optimality, status theorem_shaped, ref ../math/18_math_zero_float_law_and_exact_rational_lp_solvers.md, section 1. The Zero-Float Law and Exact Duality. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7320 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.runtime.zfnf declares this proof obligation, whitespace collapsed: id zfnf.zero_float_optimality, status theorem_shaped, ref ../math/18_math_zero_float_law_and_exact_rational_lp_solvers.md, section 1. The Zero-Float Law and Exact Duality. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7321` · Open seventh-form obligation with no declared id

- **Code**: `SNF-M5-7NF-CONJECTURE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.experimental.7nf declares this proof obligation, whitespace collapsed: status Experimental conjecture, item define executable observer-separation checks before any promotion from research status. The entry has no id. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7321 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.experimental.7nf declares this proof obligation, whitespace collapsed: status Experimental conjecture, item define executable observer-separation checks before any promotion from research status. The entry has no id. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7322` · Open WDNF obligation on a support-size floor

- **Code**: `SNF-M5-WDNF-FLOOR` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.wdp.wdnf declares this proof obligation, whitespace collapsed: id wdnf.support_size_floor, status upstream_theorem, ref 070_witnessed_difference_programme_wdp, section levels/level_00_admitted_cut.md. The declaration does not discharge the obligation. A support list containing both endpoints of a witnessed irreflexive relation has length at least two. Discharged by DER-37322.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7322 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-37322` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *DER-37322 supplies support_size_floor.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.wdp.wdnf declares this proof obligation, whitespace collapsed: id wdnf.support_size_floor, status upstream_theorem, ref 070_witnessed_difference_programme_wdp, section levels/level_00_admitted_cut.md. The declaration does not discharge the obligation. A support list containing both endpoints of a witnessed irreflexive relation has length at least two. Discharged by DER-37322.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/integration/agent4_grade_one_remainder/manifest.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7323` · Open PFNF obligation on base-retraction invariance

- **Code**: `SNF-M5-PFNF-RETRACT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.pfp.pfnf declares this proof obligation, whitespace collapsed: id pfnf.base_retraction_invariance, status upstream_theorem, ref 030_the_symbol_game_proposal_fidelity_protocol_pfp, section 0_how_to_play_the_symbol_game. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7323 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.pfp.pfnf declares this proof obligation, whitespace collapsed: id pfnf.base_retraction_invariance, status upstream_theorem, ref 030_the_symbol_game_proposal_fidelity_protocol_pfp, section 0_how_to_play_the_symbol_game. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7324` · Open bridge obligation on lossless relvar encoding

- **Code**: `SNF-M5-BRIDGE-ENCODING` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.bridge.wir_relvar declares this proof obligation, whitespace collapsed: id bridge.lossless_relvar_encoding, status theorem_shaped, statement Bridging WIR into a relvar preserves all adjacency facts and introduces zero spurious tuples. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7324 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.bridge.wir_relvar declares this proof obligation, whitespace collapsed: id bridge.lossless_relvar_encoding, status theorem_shaped, statement Bridging WIR into a relvar preserves all adjacency facts and introduces zero spurious tuples. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7325` · Open BQNF obligation on boundary exactness

- **Code**: `SNF-M5-BQNF-EXACT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.change.bqnf declares this proof obligation, whitespace collapsed: id bqnf.boundary_exactness, status theorem_shaped, ref coda_all_universe/1_the_tower/normal_forms/contracts/_paper_a_bqnf_incremental_repair.md, section 6.1. The index record is bqnf.obligation.boundary_exactness. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7325 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10052` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The BQNF validator port replays the boundary exactness verdicts of nf.change.bqnf against pinned Python outputs; this does not discharge the obligation.*
  - `DER-10054` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The composition port replays the paid revenue BQNF example against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.change.bqnf declares this proof obligation, whitespace collapsed: id bqnf.boundary_exactness, status theorem_shaped, ref coda_all_universe/1_the_tower/normal_forms/contracts/_paper_a_bqnf_incremental_repair.md, section 6.1. The index record is bqnf.obligation.boundary_exactness. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7326` · Open BQNF obligation on boundary repair soundness

- **Code**: `SNF-M5-BQNF-REPAIR` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The contract nf.change.bqnf declares this proof obligation, whitespace collapsed: id bqnf.boundary_repair_soundness, status theorem_shaped, ref coda_all_universe/1_the_tower/normal_forms/contracts/_paper_a_bqnf_incremental_repair.md, section 6.2. The index record is bqnf.obligation.boundary_repair_soundness. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7326 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10051` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The contract evaluator replays the BQNF incremental repair of nf.change.bqnf against pinned Python outputs; this does not discharge the obligation.*
  - `DER-10052` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The BQNF repair port replays the boundary repair cases of nf.change.bqnf against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The contract nf.change.bqnf declares this proof obligation, whitespace collapsed: id bqnf.boundary_repair_soundness, status theorem_shaped, ref coda_all_universe/1_the_tower/normal_forms/contracts/_paper_a_bqnf_incremental_repair.md, section 6.2. The index record is bqnf.obligation.boundary_repair_soundness. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m5.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m5_remaining_contracts.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7600` · Open tower obligation on serialize after parse

- **Code**: `SNF-M6-TOWER-ROUNDTRIP` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The tower grammar module states Obligation #2: serialize composed after parse is the identity on the AST. The tower parser module states that serialize_packet(parse_packet(s)) == s for every valid wire string. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7600 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10053` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The tower parser port replays the golden corpus round trip of parse and serialize against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The tower grammar module states Obligation #2: serialize composed after parse is the identity on the AST. The tower parser module states that serialize_packet(parse_packet(s)) == s for every valid wire string. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7601` · Open tower obligation on one outer packet

- **Code**: `SNF-M6-TOWER-ONE-PACKET` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The tower grammar module states parsing law 1: a complete input is exactly one outer packet. The tower parser module states Parsing Law 1: exactly one complete outer packet, and trailing content after that packet is refused. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7601 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10053` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The tower parser port replays the refusal of trailing content after one outer packet against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The tower grammar module states parsing law 1: a complete input is exactly one outer packet. The tower parser module states Parsing Law 1: exactly one complete outer packet, and trailing content after that packet is refused. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7602` · Open tower obligation on self-delimiting siblings

- **Code**: `SNF-M6-TOWER-LAW5` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The tower grammar module states parsing law 5: siblings require no commas because every child is self-delimiting. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7602 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The tower grammar module states parsing law 5: siblings require no commas because every child is self-delimiting. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7603` · Open tower obligation on maximal prefix recognition

- **Code**: `SNF-M6-TOWER-LAW6` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The tower grammar module states parsing law 6: the parser uses maximal recognition of the reserved prefix op<. The declaration does not discharge the obligation. At packet start the reserved prefix op< consumes all three characters and dispatches to the application branch for every suffix. The archived parser checks that prefix before its single-angle branch. Discharged by DER-37603.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7603 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-37603` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *DER-37603 supplies maximal_op_prefix.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The tower grammar module states parsing law 6: the parser uses maximal recognition of the reserved prefix op<. The declaration does not discharge the obligation. At packet start the reserved prefix op< consumes all three characters and dispatches to the application branch for every suffix. The archived parser checks that prefix before its single-angle branch. Discharged by DER-37603.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/integration/agent4_grade_one_remainder/manifest.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7604` · Open wiring obligation on sequential associativity

- **Code**: `SNF-M6-WIRE-ASSOC` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The wiring module states sequential associativity: eval(seq(seq(A, B), C)) == eval(seq(A, seq(B, C))) == eval(seq(A, B, C)). The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7604 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10055` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The IR wiring port replays the sequential associativity cases against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The wiring module states sequential associativity: eval(seq(seq(A, B), C)) == eval(seq(A, seq(B, C))) == eval(seq(A, B, C)). The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7605` · Open wiring obligation on severity-join commutativity

- **Code**: `SNF-M6-WIRE-JOIN` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The wiring module states commutativity of the terminal severity join and commutativity of counterexample and loss-chain merging in a parallel composition. The declaration does not discharge the obligation. Canonical severity join commutes for the seven registered terminals. Loss entries are sorted by the entire triple before chaining. The stable counterexample sort omits collapsed_image. Two actual rejected branches give images [0,1] and [1,0] on reversal, refuting commutativity of the ordered witnesses. Discharged by DER-37605.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7605 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10055` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The IR wiring port replays the parallel severity join cases against pinned Python outputs; this does not discharge the obligation.*
  - `DER-37605` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *DER-37605 supplies severity_join, stable_key_tie.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The wiring module states commutativity of the terminal severity join and commutativity of counterexample and loss-chain merging in a parallel composition. The declaration does not discharge the obligation. Canonical severity join commutes for the seven registered terminals. Loss entries are sorted by the entire triple before chaining. The stable counterexample sort omits collapsed_image. Two actual rejected branches give images [0,1] and [1,0] on reversal, refuting commutativity of the ordered witnesses. Discharged by DER-37605.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`, `dag/derivations/integration/agent4_grade_one_remainder/manifest.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DISCHARGED_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7606` · Open wiring obligation on loss-chain accumulation

- **Code**: `SNF-M6-WIRE-LOSS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The wiring module states Merkle loss-chain accumulation across multi-hop lossy projections, with each hop binding the previous head, the contract id, the erased attributes, and the ledger digest. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7606 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10055` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The IR wiring port replays the loss-chain accumulation across lossy hops against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The wiring module states Merkle loss-chain accumulation across multi-hop lossy projections, with each hop binding the previous head, the contract id, the erased attributes, and the ledger digest. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7607` · Open wiring obligation on fail-closed short-circuit

- **Code**: `SNF-M6-WIRE-SHORT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The wiring module states fail-closed short-circuiting in a sequential composition on the first blocking terminal among Recompute, Invalidate, Reject, and Refuse. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7607 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10055` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The IR wiring port replays the fail-closed short-circuit of sequential passes against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The wiring module states fail-closed short-circuiting in a sequential composition on the first blocking terminal among Recompute, Invalidate, Reject, and Refuse. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7608` · Open wiring obligation separating certification from authorization

- **Code**: `SNF-M6-WIRE-AUTH` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  The wiring module states that leaf, sequential, and parallel passes emit authorized false, and that only a guard pass whose verifier identity differs from the producer identity and whose outcome is authorized sets authorized true. certified_implies_authorized stays false. The declaration does not discharge the obligation. No Lean module in this repo states it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-7999` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *OWE-7608 takes the simplex normal forms intake admission from OWE-7999 and stays off the seven rungs.*
  - `DER-10055` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The IR wiring port replays the guard pass authorization cases against pinned Python outputs; this does not discharge the obligation.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: The wiring module states that leaf, sequential, and parallel passes emit authorized false, and that only a guard pass whose verifier identity differs from the producer identity and whose outcome is authorized sets authorized true. certified_implies_authorized stays false. The declaration does not discharge the obligation. No Lean module in this repo states it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m6.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m6_package_tooling.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-7999`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-7999` · Simplex normal forms retirement intake

- **Code**: `SNF-INTAKE-HUB` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `snf_retirement_intake_2026_11_17`
- **1. Statement and Terms (`holds_on`)**:
  Every file tracked at simplex-normal-forms 17a9adf was hashed and read for the retirement into this repo (dag/derivations/10_snf_retirement/source_file_receipts.md). Each proof obligation that a source contract declares and no node states is registered as one OWED node in OWE-7000 to OWE-7608, off the main line. Registering it establishes nothing: it is an obligation to state the claim in Lean or Rust and register it, or to record why the graph does not need it.
  *Terms required*: `snf_retirement_intake_2026_11_17`.
- **2. Input Nodes and Typed Edges**:
  - No upstream DAG edges (root term, intake boundary, or self-contained floor node).
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`snf_retirement_intake_2026_11_17`) required to discharge it: Every file tracked at simplex-normal-forms 17a9adf was hashed and read for the retirement into this repo (dag/derivations/10_snf_retirement/source_file_receipts.md). Each proof obligation that a source contract declares and no node states is registered as one OWED node in OWE-7000 to OWE-7608, off the main line. Registering it establishes nothing: it is an obligation to state the claim in Lean or Rust and register it, or to record why the graph does not need it.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/PLAN.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`snf_retirement_intake_2026_11_17`) plus a source-bound verification receipt.

---

### `DER-10000` · Zero repair residual of an exact coboundary

- **Code**: `SNF-M9-RESIDUAL-ZERO` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On an oriented arrow, the repair residual of a coboundary against its own potential is zero. The residual of a cochain against a potential is the cochain value minus (the potential at the target minus the potential at the source), and that residual is zero when the cochain is the coboundary of the same potential. This is residual_zero_of_exact in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. exact_repair_vanishes in the external source is this same residual cancellation and is not given a second node. Repair composition, repair identity, and d1 preservation are DER-10007.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10000 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.BqnfSlice` (`lean4/SnfRetirement/BqnfSlice.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On an oriented arrow, the repair residual of a coboundary against its own potential is zero. The residual of a cochain against a potential is the cochain value minus (the potential at the target minus the potential at the source), and that residual is zero when the cochain is the coboundary of the same potential. This is residual_zero_of_exact in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. exact_repair_vanishes in the external source is this same residual cancellation and is not given a second node. Repair composition, repair identity, and d1 preservation are DER-10007.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `residual_zero_of_exact`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/bqnf_slice_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/BqnfSlice.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10001` · Circulation of a 3-cycle coboundary is zero

- **Code**: `SNF-M9-CIRCULATION-COBOUNDARY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On the oriented 3-cycle with vertices a, b, and c, the circulation of any integer coboundary is zero: (the potential at b minus the potential at a) plus (the potential at c minus the potential at b) plus (the potential at a minus the potential at c) is zero. This is circulation_of_coboundary in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. circulation_coboundary_zero in the external source is this same 3-cycle cancellation. Circulation invariance under repairs and the nonzero-circulation repair obstruction stay on OWE-3387.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10001 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.BqnfSlice` (`lean4/SnfRetirement/BqnfSlice.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On the oriented 3-cycle with vertices a, b, and c, the circulation of any integer coboundary is zero: (the potential at b minus the potential at a) plus (the potential at c minus the potential at b) plus (the potential at a minus the potential at c) is zero. This is circulation_of_coboundary in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. circulation_coboundary_zero in the external source is this same 3-cycle cancellation. Circulation invariance under repairs and the nonzero-circulation repair obstruction stay on OWE-3387.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `circulation_of_coboundary`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/bqnf_slice_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/BqnfSlice.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10002` · Nonzero circulation admits no potential

- **Code**: `SNF-M9-NONZERO-CIRCULATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If the circulation of an integer arrow cochain on that 3-cycle is nonzero, no vertex potential makes the repair residual zero on every arrow. This is nonzero_circulation_rules_out_potential in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. The repair-invariance form of the obstruction is DER-10008; together they discharge OWE-3387.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10002 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.BqnfSlice` (`lean4/SnfRetirement/BqnfSlice.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If the circulation of an integer arrow cochain on that 3-cycle is nonzero, no vertex potential makes the repair residual zero on every arrow. This is nonzero_circulation_rules_out_potential in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. The repair-invariance form of the obstruction is DER-10008; together they discharge OWE-3387.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `nonzero_circulation_rules_out_potential`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/bqnf_slice_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/BqnfSlice.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10003` · Declared-face boundary composition is zero

- **Code**: `SNF-M9-DECLARED-FACE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Where a face is three oriented arrows whose endpoints match head to tail, d1 composed with d0 is zero. This is d1_d0_of_declared_face in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. The filled-triangle form and the repair composition, identity, and d1 preservation laws are DER-10007.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10003 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.BqnfSlice` (`lean4/SnfRetirement/BqnfSlice.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Where a face is three oriented arrows whose endpoints match head to tail, d1 composed with d0 is zero. This is d1_d0_of_declared_face in lean4/SnfRetirement/BqnfSlice.lean. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. The filled-triangle form and the repair composition, identity, and d1 preservation laws are DER-10007.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `d1_d0_of_declared_face`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/bqnf_slice_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/BqnfSlice.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10004` · Grouped integer sum agrees after append

- **Code**: `SNF-M9-GROUP-SUM` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Appending rows adds their grouped integer sums, and appending one row whose label is the queried group adds that amount to the group sum. These are groupSum_append and insert_agrees_with_recomputed_group_sum in lean4/SnfRetirement/BqnfSlice.lean. The two statements do not use d1 or d0. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. The (SUM, COUNT) fibre separation and the empty-delete refusal are DER-10010.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10004 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.BqnfSlice` (`lean4/SnfRetirement/BqnfSlice.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Appending rows adds their grouped integer sums, and appending one row whose label is the queried group adds that amount to the group sum. These are groupSum_append and insert_agrees_with_recomputed_group_sum in lean4/SnfRetirement/BqnfSlice.lean. The two statements do not use d1 or d0. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341. The (SUM, COUNT) fibre separation and the empty-delete refusal are DER-10010.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `groupSum_append`, `insert_agrees_with_recomputed_group_sum`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/bqnf_slice_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/BqnfSlice.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10005` · Declared-face nilpotence beside two unequal one-row group sums

- **Code**: `SNF-M9-FACE-NOT-SUM` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The conjunction of d1_d0_of_declared_face (d1 composed with d0 is zero on a declared face) with the closed fact that the one-row lists (North, 0) and (North, 1) have different group sums. The theorem does not relate the two conjuncts: d1 does not take rows as input, so it records only that face nilpotence carries no information about a grouped sum. This is d1_d0_does_not_determine_group_sum in lean4/SnfRetirement/BqnfSlice.lean, a faithful port of the source statement. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10005 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.BqnfSlice` (`lean4/SnfRetirement/BqnfSlice.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The conjunction of d1_d0_of_declared_face (d1 composed with d0 is zero on a declared face) with the closed fact that the one-row lists (North, 0) and (North, 1) have different group sums. The theorem does not relate the two conjuncts: d1 does not take rows as input, so it records only that face nilpotence carries no information about a grouped sum. This is d1_d0_does_not_determine_group_sum in lean4/SnfRetirement/BqnfSlice.lean, a faithful port of the source statement. The source file lean4/SimplexNf/BqnfSlice.lean at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `d1_d0_does_not_determine_group_sum`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/bqnf_slice_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/BqnfSlice.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10006` · No-defect return route is Preserve

- **Code**: `SNF-M9-ZERO-DEFECT-ROUTE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With the defect flag off, the return route is Preserve for every circulation and every extension flag: route_transition false circ hasExtension = Preserve. This is zero_defect_preserves in lean4/SnfRetirement/ExternalBqnf.lean, stated for all arguments (the source states only the closed instance route_transition false 0 false). The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. The balanced defect is DER-10011 and the obstruction routes are DER-10012.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10006 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.ExternalBqnf` (`lean4/SnfRetirement/ExternalBqnf.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: With the defect flag off, the return route is Preserve for every circulation and every extension flag: route_transition false circ hasExtension = Preserve. This is zero_defect_preserves in lean4/SnfRetirement/ExternalBqnf.lean, stated for all arguments (the source states only the closed instance route_transition false 0 false). The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. The balanced defect is DER-10011 and the obstruction routes are DER-10012.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `zero_defect_preserves`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/ExternalBqnf.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10007` · Potential repairs compose, have an identity and preserve d1

- **Code**: `SNF-M9-REPAIR-ACTION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a filled triangle (v0, v1, v2) with the alternating boundary d1 g = g(v1,v2) - g(v0,v2) + g(v0,v1), d1 composed with d0 is zero. The repair residual of a cochain against a potential (the source repair_op) composes additively: repairing by beta and then by alpha is repairing by alpha + beta. The zero potential is the identity repair, and every repair leaves d1 unchanged. These are d1t_d0_cancellation, repair_composition, repair_identity and repair_preserves_d1t in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-4546.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10007 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10000` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The repair laws use the residual of DER-10000.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.ExternalBqnf` (`lean4/SnfRetirement/ExternalBqnf.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On a filled triangle (v0, v1, v2) with the alternating boundary d1 g = g(v1,v2) - g(v0,v2) + g(v0,v1), d1 composed with d0 is zero. The repair residual of a cochain against a potential (the source repair_op) composes additively: repairing by beta and then by alpha is repairing by alpha + beta. The zero potential is the identity repair, and every repair leaves d1 unchanged. These are d1t_d0_cancellation, repair_composition, repair_identity and repair_preserves_d1t in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-4546.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `d1t_d0_cancellation`, `repair_composition`, `repair_identity`, `repair_preserves_d1t`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/ExternalBqnf.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10008` · Circulation is invariant under every potential repair

- **Code**: `SNF-M9-CIRCULATION-INVARIANT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On the oriented 3-cycle, the circulation of the repair residual of any cochain against any potential equals the circulation of the cochain. With DER-10002 (no potential repairs a cochain of nonzero circulation) this is the source pair circulation_invariant_under_repairs and non_exact_circulation_unrepairable. This is circulation_invariant_under_repairs in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together with DER-10002 it discharges OWE-3387.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10008 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Repair invariance is the coboundary cancellation of DER-10001 applied to the residual.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.ExternalBqnf` (`lean4/SnfRetirement/ExternalBqnf.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On the oriented 3-cycle, the circulation of the repair residual of any cochain against any potential equals the circulation of the cochain. With DER-10002 (no potential repairs a cochain of nonzero circulation) this is the source pair circulation_invariant_under_repairs and non_exact_circulation_unrepairable. This is circulation_invariant_under_repairs in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together with DER-10002 it discharges OWE-3387.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `circulation_invariant_under_repairs`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/ExternalBqnf.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10009` · The scalar mean is not a sufficient report under insertion

- **Code**: `SNF-M9-SCALAR-MEAN` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The histories {1, 5} and {2, 3, 4} both have mean 3. After inserting 9 their means are 15/3 and 18/4, which are not equal as ratios. So no update rule that reads only the old mean 3 and the inserted value 9 returns a ratio equal to both. These are histories_share_mean_three, updated_means_distinct and report_insufficiency_scalar_mean in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-3389.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10009 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.ExternalBqnf` (`lean4/SnfRetirement/ExternalBqnf.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The histories {1, 5} and {2, 3, 4} both have mean 3. After inserting 9 their means are 15/3 and 18/4, which are not equal as ratios. So no update rule that reads only the old mean 3 and the inserted value 9 returns a ratio equal to both. These are histories_share_mean_three, updated_means_distinct and report_insufficiency_scalar_mean in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-3389.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `histories_share_mean_three`, `updated_means_distinct`, `report_insufficiency_scalar_mean`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/ExternalBqnf.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10010` · The (SUM, COUNT) report separates the histories and updates soundly

- **Code**: `SNF-M9-SUM-COUNT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The (SUM, COUNT) report of a list of integers is its sum and its length. The reports of {1, 5} and {2, 3, 4} differ. For every history, inserting a value on the report equals the report of the extended history, replacing one value equals the report of the edited history, and deleting one value from a nonempty history equals the report of the remaining history. Deleting from the empty report is refused. These are listSum_append, extended_representation_separates_fibers, extended_insert_sound, extended_update_sound, extended_delete_sound and empty_sum_count_delete_is_refused in lean4/SnfRetirement/ExternalBqnf.lean, stated for all histories (the source states closed instances). The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-3388.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10010 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.ExternalBqnf` (`lean4/SnfRetirement/ExternalBqnf.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The (SUM, COUNT) report of a list of integers is its sum and its length. The reports of {1, 5} and {2, 3, 4} differ. For every history, inserting a value on the report equals the report of the extended history, replacing one value equals the report of the edited history, and deleting one value from a nonempty history equals the report of the remaining history. Deleting from the empty report is refused. These are listSum_append, extended_representation_separates_fibers, extended_insert_sound, extended_update_sound, extended_delete_sound and empty_sum_count_delete_is_refused in lean4/SnfRetirement/ExternalBqnf.lean, stated for all histories (the source states closed instances). The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-3388.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `listSum_append`, `extended_representation_separates_fibers`, `extended_insert_sound`, `extended_update_sound`, `extended_delete_sound`, `empty_sum_count_delete_is_refused`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/ExternalBqnf.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10011` · Zero circulation does not mean the zero potential repairs

- **Code**: `SNF-M9-BALANCED-DEFECT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A defect with zero circulation is routed to the unresolved residual, whatever the extension flag. The balanced defect (1 on a to b, -1 on b to c, 0 elsewhere) has zero circulation, the zero potential leaves residual 1 on a to b, and the potential 0, 1, 0 on a, b, c makes the residual zero on the three cycle arrows. These are exact_zero_circulation_is_not_the_zero_potential, balanced_defect_has_zero_circulation, zero_potential_does_not_cancel_balanced_defect and balanced_defect_is_exact in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-4547.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10011 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The balanced defect has zero circulation without being a coboundary of the zero potential.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.ExternalBqnf` (`lean4/SnfRetirement/ExternalBqnf.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A defect with zero circulation is routed to the unresolved residual, whatever the extension flag. The balanced defect (1 on a to b, -1 on b to c, 0 elsewhere) has zero circulation, the zero potential leaves residual 1 on a to b, and the potential 0, 1, 0 on a, b, c makes the residual zero on the three cycle arrows. These are exact_zero_circulation_is_not_the_zero_potential, balanced_defect_has_zero_circulation, zero_potential_does_not_cancel_balanced_defect and balanced_defect_is_exact in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-4547.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `exact_zero_circulation_is_not_the_zero_potential`, `balanced_defect_has_zero_circulation`, `zero_potential_does_not_cancel_balanced_defect`, `balanced_defect_is_exact`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/ExternalBqnf.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10012` · A nonzero obstruction routes to the extension or keeps its remainder

- **Code**: `SNF-M9-OBSTRUCTION-ROUTES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With the defect flag on and a nonzero circulation, the return route is the extended regime when an extension is available and otherwise the retained remainder carrying that circulation. These are obstruction_routes_to_extension and unextended_obstruction_retains_remainder in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-4548.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10012 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10006` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Both read the same route_transition; DER-10012 covers the defect branches.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `SnfRetirement.ExternalBqnf` (`lean4/SnfRetirement/ExternalBqnf.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_slice.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: With the defect flag on and a nonzero circulation, the return route is the extended regime when an extension is available and otherwise the retained remainder carrying that circulation. These are obstruction_routes_to_extension and unextended_obstruction_retains_remainder in lean4/SnfRetirement/ExternalBqnf.lean. The source file lean4/SimplexNf/ExternalBqnf.lean at commit 73d3df71801edd9119c75c4ff7b744254c79ec04 has sha256 655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e. Together they discharge OWE-4548.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `obstruction_routes_to_extension`, `unextended_obstruction_retains_remainder`
  - **Lean verification receipt**: `dag/derivations/10_snf_retirement/evidence/lean_receipts/external_bqnf_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m9_bqnf_slice.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/SnfRetirement/ExternalBqnf.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10050` · Finite cochain checker refuses nonzero circulation

- **Code**: `SNF-M10-RUST-EXACTNESS` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On each shared fixture the finite checker in code/rust/src/checks/checks_g03/src/bqnf_exactness.rs returns either a potential that an independent arrow check accepts, or a closed sequence of oriented arrow indices whose independent signed sum equals the reported nonzero circulation. A nonzero circulation is not accepted as exact. The fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. The disconnected fixture keeps an independent additive constant on the second component. Targeted rows also cover two parallel arrows, two antiparallel arrows, a one-arrow loop, and a witness whose arrow index or endpoint is outside the graph. Overflow is a refusal, not a wrapped value. The checker does not read faces. It cites nonzero_circulation_rules_out_potential in SnfRetirement.BqnfSlice, recorded as DER-10002, which this node derives from. The source file code/rust/src/lib.rs at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16. The source file code/rust/tests/bqnf_checker.rs at that commit has sha256 852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6. There is no Lean module for this node. Finite checks do not replace the Lean statements on DER-10000 through DER-10012.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10050 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10002` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite checker refuses the obstruction stated by DER-10002.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/checks_g03/src/bqnf_exactness.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On each shared fixture the finite checker in code/rust/src/checks/checks_g03/src/bqnf_exactness.rs returns either a potential that an independent arrow check accepts, or a closed sequence of oriented arrow indices whose independent signed sum equals the reported nonzero circulation. A nonzero circulation is not accepted as exact. The fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. The disconnected fixture keeps an independent additive constant on the second component. Targeted rows also cover two parallel arrows, two antiparallel arrows, a one-arrow loop, and a witness whose arrow index or endpoint is outside the graph. Overflow is a refusal, not a wrapped value. The checker does not read faces. It cites nonzero_circulation_rules_out_potential in SnfRetirement.BqnfSlice, recorded as DER-10002, which this node derives from. The source file code/rust/src/lib.rs at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16. The source file code/rust/tests/bqnf_checker.rs at that commit has sha256 852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6. There is no Lean module for this node. Finite checks do not replace the Lean statements on DER-10000 through DER-10012.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/test_snf_retirement_m10.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m10_rust_python_checkers.md`, `dag/derivations/10_snf_retirement/source_file_receipts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10051` · Rust port of the normal forms contract layer matches pinned Python outputs

- **Code**: `SNF-M13-RUST-CONTRACTS` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The Rust module code/rust/src/checks/normal_forms/src/contracts ports the contract model and parser, the golden schemas, the v0 and v1 contract validators, the schema totality fences, the relational and incremental evaluator of nf_evaluator.py, and the contract catalog from the simplex-normal-forms Python package at source commit 17a9adf. It reads the 121 contracts from the JSON copies in dag/derivations/10_snf_retirement/contracts_json, whose MANIFEST.json records the SHA-256 of each source YAML file and of its JSON copy. Its 34 tests in 5 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10051 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/normal_forms/src/lib.rs`, `code/rust/src/checks/normal_forms/src/contracts/catalog.rs`, `code/rust/src/checks/normal_forms/src/contracts/evaluator.rs`, `code/rust/src/checks/normal_forms/src/contracts/golden/contract_schema.rs`, `code/rust/src/checks/normal_forms/src/contracts/golden/definitions.rs`, `code/rust/src/checks/normal_forms/src/contracts/golden/lax.rs`, `code/rust/src/checks/normal_forms/src/contracts/golden/mod.rs`, `code/rust/src/checks/normal_forms/src/contracts/golden/standard_schema.rs`, `code/rust/src/checks/normal_forms/src/contracts/json.rs`, `code/rust/src/checks/normal_forms/src/contracts/mod.rs`, `code/rust/src/checks/normal_forms/src/contracts/model.rs`, `code/rust/src/checks/normal_forms/src/contracts/parser.rs`, `code/rust/src/checks/normal_forms/src/contracts/paths.rs`, `code/rust/src/checks/normal_forms/src/contracts/pyvalue.rs`, `code/rust/src/checks/normal_forms/src/contracts/schema_totality.rs`, `code/rust/src/checks/normal_forms/src/contracts/validate_v0.rs`, `code/rust/src/checks/normal_forms/src/contracts/validate_v1.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The Rust module code/rust/src/checks/normal_forms/src/contracts ports the contract model and parser, the golden schemas, the v0 and v1 contract validators, the schema totality fences, the relational and incremental evaluator of nf_evaluator.py, and the contract catalog from the simplex-normal-forms Python package at source commit 17a9adf. It reads the 121 contracts from the JSON copies in dag/derivations/10_snf_retirement/contracts_json, whose MANIFEST.json records the SHA-256 of each source YAML file and of its JSON copy. Its 34 tests in 5 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (5)**: `code/rust/src/checks/normal_forms/tests/contracts_catalog.rs`, `code/rust/src/checks/normal_forms/tests/contracts_evaluator.rs`, `code/rust/src/checks/normal_forms/tests/contracts_model.rs`, `code/rust/src/checks/normal_forms/tests/contracts_mutations.rs`, `code/rust/src/checks/normal_forms/tests/contracts_totality.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m13_rust_port.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10052` · Rust port of the normal forms cochain and BQNF layer matches pinned Python outputs

- **Code**: `SNF-M13-RUST-COCHAIN` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The Rust module code/rust/src/checks/normal_forms/src/cochain ports the ROP layer, the sales cochain, BQNF repair, extrema, validation and f-sign checks, the SN forms and their dispatch, and the evaluator, whose SQLite tables are replaced by an in-memory store from the simplex-normal-forms Python package at source commit 17a9adf. Its 44 tests in 10 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10052 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10050` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The BQNF repair in the cochain port applies coboundary deltas to defects; DER-10050 is the finite checker that refuses a defect with nonzero circulation, which no such delta makes exact.*
  - `DER-10051` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The SN dispatch of the cochain port reads the contract JSON copies that the contract layer of DER-10051 loads and validates.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/normal_forms/src/cochain/bqnf_extrema.rs`, `code/rust/src/checks/normal_forms/src/cochain/bqnf_fsign.rs`, `code/rust/src/checks/normal_forms/src/cochain/bqnf_repair.rs`, `code/rust/src/checks/normal_forms/src/cochain/bqnf_validator.rs`, `code/rust/src/checks/normal_forms/src/cochain/evaluator.rs`, `code/rust/src/checks/normal_forms/src/cochain/fixture_ports.rs`, `code/rust/src/checks/normal_forms/src/cochain/mod.rs`, `code/rust/src/checks/normal_forms/src/cochain/pyval.rs`, `code/rust/src/checks/normal_forms/src/cochain/relational_eval.rs`, `code/rust/src/checks/normal_forms/src/cochain/rop.rs`, `code/rust/src/checks/normal_forms/src/cochain/sales_cochain.rs`, `code/rust/src/checks/normal_forms/src/cochain/sn_dispatch.rs`, `code/rust/src/checks/normal_forms/src/cochain/sn_forms.rs`, `code/rust/src/checks/normal_forms/src/cochain/store.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The Rust module code/rust/src/checks/normal_forms/src/cochain ports the ROP layer, the sales cochain, BQNF repair, extrema, validation and f-sign checks, the SN forms and their dispatch, and the evaluator, whose SQLite tables are replaced by an in-memory store from the simplex-normal-forms Python package at source commit 17a9adf. Its 44 tests in 10 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (10)**: `code/rust/src/checks/normal_forms/tests/cochain_bqnf_fsign.rs`, `code/rust/src/checks/normal_forms/tests/cochain_bqnf_validator.rs`, `code/rust/src/checks/normal_forms/tests/cochain_fixtures.rs`, `code/rust/src/checks/normal_forms/tests/cochain_normal_forms.rs`, `code/rust/src/checks/normal_forms/tests/cochain_pyval.rs`, `code/rust/src/checks/normal_forms/tests/cochain_quantile_boundaries.rs`, `code/rust/src/checks/normal_forms/tests/cochain_rop.rs`, `code/rust/src/checks/normal_forms/tests/cochain_sn_forms.rs`, `code/rust/src/checks/normal_forms/tests/cochain_store.rs`, `code/rust/src/checks/normal_forms/tests/cochain_streams.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m13_rust_port.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10053` · Rust port of the normal forms domain layer matches pinned Python outputs

- **Code**: `SNF-M13-RUST-DOMAIN` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The Rust module code/rust/src/checks/normal_forms/src/domain ports the tower grammar and parser, the relational forms (attribute closure, candidate keys, minimal cover, chase and decomposition), the topology and quantum forms, reconciliation, ASRF, contract validation and the domain index from the simplex-normal-forms Python package at source commit 17a9adf. Its 25 tests in 6 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10053 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/normal_forms/src/domain/asrf.rs`, `code/rust/src/checks/normal_forms/src/domain/contract_validation.rs`, `code/rust/src/checks/normal_forms/src/domain/contracts.rs`, `code/rust/src/checks/normal_forms/src/domain/error.rs`, `code/rust/src/checks/normal_forms/src/domain/examples.rs`, `code/rust/src/checks/normal_forms/src/domain/mod.rs`, `code/rust/src/checks/normal_forms/src/domain/nf_domain_index.rs`, `code/rust/src/checks/normal_forms/src/domain/pyfmt.rs`, `code/rust/src/checks/normal_forms/src/domain/quantum_forms.rs`, `code/rust/src/checks/normal_forms/src/domain/reconciliation.rs`, `code/rust/src/checks/normal_forms/src/domain/relational.rs`, `code/rust/src/checks/normal_forms/src/domain/relational_advanced.rs`, `code/rust/src/checks/normal_forms/src/domain/relational_extensions.rs`, `code/rust/src/checks/normal_forms/src/domain/scalar.rs`, `code/rust/src/checks/normal_forms/src/domain/topology.rs`, `code/rust/src/checks/normal_forms/src/domain/tower/golden_corpus.rs`, `code/rust/src/checks/normal_forms/src/domain/tower/grammar.rs`, `code/rust/src/checks/normal_forms/src/domain/tower/mod.rs`, `code/rust/src/checks/normal_forms/src/domain/tower/parser.rs`, `code/rust/src/checks/normal_forms/src/domain/tower_forms.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The Rust module code/rust/src/checks/normal_forms/src/domain ports the tower grammar and parser, the relational forms (attribute closure, candidate keys, minimal cover, chase and decomposition), the topology and quantum forms, reconciliation, ASRF, contract validation and the domain index from the simplex-normal-forms Python package at source commit 17a9adf. Its 25 tests in 6 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (6)**: `code/rust/src/checks/normal_forms/tests/domain_contracts.rs`, `code/rust/src/checks/normal_forms/tests/domain_forms_reference.rs`, `code/rust/src/checks/normal_forms/tests/domain_relational_properties.rs`, `code/rust/src/checks/normal_forms/tests/domain_relational_reference.rs`, `code/rust/src/checks/normal_forms/tests/domain_research_forum.rs`, `code/rust/src/checks/normal_forms/tests/domain_tower_golden.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m13_rust_port.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10054` · Rust port of the normal forms multi-hop composition matches pinned Python outputs

- **Code**: `SNF-M13-RUST-COMPOSITION` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The Rust module code/rust/src/checks/normal_forms/src/composition ports the multi-hop composition pipeline, the sealed loss ledger and the four example modules it is built from from the simplex-normal-forms Python package at source commit 17a9adf. Its 36 tests in 2 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10054 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10053` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The multi-hop composition reuses the reconciliation, freshness and loss-ledger checks of the domain port DER-10053.*
  - `DER-10052` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The composition hops use the Python value helpers of the cochain port DER-10052, and the paid revenue example calls its BQNF validator.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/normal_forms/src/composition/examples.rs`, `code/rust/src/checks/normal_forms/src/composition/ledger.rs`, `code/rust/src/checks/normal_forms/src/composition/mod.rs`, `code/rust/src/checks/normal_forms/src/composition/pyhelp.rs`, `code/rust/src/checks/normal_forms/src/composition/relational_hop.rs`, `code/rust/src/checks/normal_forms/src/composition/stream_hops.rs`, `code/rust/src/checks/normal_forms/src/composition/transport_hops.rs`, `code/rust/src/checks/normal_forms/src/composition/watermark.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The Rust module code/rust/src/checks/normal_forms/src/composition ports the multi-hop composition pipeline, the sealed loss ledger and the four example modules it is built from from the simplex-normal-forms Python package at source commit 17a9adf. Its 36 tests in 2 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (2)**: `code/rust/src/checks/normal_forms/tests/composition_examples.rs`, `code/rust/src/checks/normal_forms/tests/composition_multi_hop.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m13_rust_port.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10055` · Rust port of the normal forms IR layer matches pinned Python outputs

- **Code**: `SNF-M13-RUST-IR` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The Rust module code/rust/src/checks/normal_forms/src/ir ports the IR kernel, subsumption, pipeline wiring and the lowering to SQL text from the simplex-normal-forms Python package at source commit 17a9adf. Its 31 tests in 5 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-10055 takes the Lean-core host admission from OWE-01. This admission does not place the node on rungs R1 through R7.*
  - `DER-10054` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The IR kernel builds and verifies CODA_MUR loss ledgers with the sealed-ledger functions of the composition port DER-10054.*
  - `DER-10053` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The IR kernel states its functional dependencies with the relational types of the domain port DER-10053.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/normal_forms/src/ir/kernel.rs`, `code/rust/src/checks/normal_forms/src/ir/lowering.rs`, `code/rust/src/checks/normal_forms/src/ir/mod.rs`, `code/rust/src/checks/normal_forms/src/ir/pyrandom.rs`, `code/rust/src/checks/normal_forms/src/ir/subsumption.rs`, `code/rust/src/checks/normal_forms/src/ir/wiring.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The Rust module code/rust/src/checks/normal_forms/src/ir ports the IR kernel, subsumption, pipeline wiring and the lowering to SQL text from the simplex-normal-forms Python package at source commit 17a9adf. Its 31 tests in 5 test files replay the Python test cases and compare each result with an output recorded from the Python at that commit. What is checked is that the port agrees with those pinned reference outputs on the replayed cases. This is not a proof of any contract statement, and no obligation of the source contracts is discharged here. The behaviour differences and the parts left out are listed in dag/derivations/10_snf_retirement/m13_rust_port.md. There is no Lean module for this node.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (5)**: `code/rust/src/checks/normal_forms/tests/ir_kernel.rs`, `code/rust/src/checks/normal_forms/tests/ir_lowering.rs`, `code/rust/src/checks/normal_forms/tests/ir_pyrandom.rs`, `code/rust/src/checks/normal_forms/tests/ir_subsumption.rs`, `code/rust/src/checks/normal_forms/tests/ir_wiring.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/10_snf_retirement/m13_rust_port.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.
