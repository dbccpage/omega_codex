# Stage 12 · Finite Horizon, HaPPY Code Patch & Black Hole Accounting

- **Folder Path**: `dag/derivations/12_black_holes/`
- **Place in the Derivation**: Rung 7–8 (Finite horizon fibre accounting DER-12800 and HaPPY ternary patch DER-12801)
- **Canonical Reading Entry**: [`dag/derivations/12_black_holes/der_12800_report_fibre.md`](der_12800_report_fibre.md)
- **Primary DAG Claims**: 4 (`DERIVED`: 3, `OWED`: 1)
- **Total Referencing DAG Claims**: 7

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_12800_report_fibre.md` in `12_black_holes` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_12800_report_fibre.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `6` tracked files in `dag/derivations/12_black_holes/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 2 |
| `receipt` | 4 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 6 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 6 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **4** DAG claims (`DERIVED`: 3, `OWED`: 1; status breakdown: `DISCHARGED_PROOF_OBLIGATION`: 1, `LEAN4_AND_RUST_VERIFIED`: 3). Each claim below answers the five canonical questions on its declared `holds_on` terms:

### `DER-12800` · Finite horizon: a reversible step moves report loss along unchanged, and mass keeping does not give injectivity

- **Code**: `FINITE-HORIZON-REPORT-FIBRE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/BlackHoles/ReportFibre.lean (new core-only derivation, Milestone 8 sub-derivations 8.1 and 8.5; no imports; axioms within propext and Quot.sound). Terms: a carrier of full states, a step with an explicitly supplied two-sided inverse (Reversible), and a report r, the part of the state the outside keeps. A read-back of r recovers every state from its report; a horizon here means only a report with no read-back. A read-back forces an injective report (readsBack_injective, no_readBack_of_merge), and for a reversible step the report after the step has a read-back exactly when the report before it has one (readBack_after_step_iff), so a reversible step neither creates nor removes report loss. Mass keeping does not give injectivity: the population map of [[1,1],[0,0]] keeps the total of every count vector and merges (1,0) and (0,1) (mass_keeping_not_injective). The integer map (a,b) to (a+b,a-b) is injective and applied twice is doubling, yet no integer linear map undoes it (hadamard_no_integer_inverse); an inverse needs the coefficients extended by 1/2, a term not supplied here. Fixture on (inside, outside) bits: (i,o) to (i, o xor i) is its own inverse, the outside bit after it has no read-back and fibres of 2, and adding the inside bit restores a read-back. Rust checks every bijection of 0..n for n at most 5 against every report into 0..m for m at most 3 (35722 pairs), every 2 x 2 and 3 x 3 count matrix with entries 0..2 (mass kept exactly when columns sum to 1; injective among those exactly for permutation matrices, 2 of 4 and 6 of 27), and the 8 integer matrices with entries in -3..3 and K^T K = 2I (none has an integer inverse). Seven statement mutations fail to compile. Finite only: no claim about astrophysical black holes, Hawking radiation or the information problem. General fibre-size invariance is owed (OWE-10800).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `BlackHoles.ReportFibre` (`fm/lean/Math/BlackHoles/ReportFibre.lean`) and Rust implementation `code/rust/math/information_theory/information/report_fibre.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/BlackHoles/ReportFibre.lean (new core-only derivation, Milestone 8 sub-derivations 8.1 and 8.5; no imports; axioms within propext and Quot.sound). Terms: a carrier of full states, a step with an explicitly supplied two-sided inverse (Reversible), and a report r, the part of the state the outside keeps. A read-back of r recovers every state from its report; a horizon here means only a report with no read-back. A read-back forces an injective report (readsBack_injective, no_readBack_of_merge), and for a reversible step the report after the step has a read-back exactly when the report before it has one (readBack_after_step_iff), so a reversible step neither creates nor removes report loss. Mass keeping does not give injectivity: the population map of [[1,1],[0,0]] keeps the total of every count vector and merges (1,0) and (0,1) (mass_keeping_not_injective). The integer map (a,b) to (a+b,a-b) is injective and applied twice is doubling, yet no integer linear map undoes it (hadamard_no_integer_inverse); an inverse needs the coefficients extended by 1/2, a term not supplied here. Fixture on (inside, outside) bits: (i,o) to (i, o xor i) is its own inverse, the outside bit after it has no read-back and fibres of 2, and adding the inside bit restores a read-back. Rust checks every bijection of 0..n for n at most 5 against every report into 0..m for m at most 3 (35722 pairs), every 2 x 2 and 3 x 3 count matrix with entries 0..2 (mass kept exactly when columns sum to 1; injective among those exactly for permutation matrices, 2 of 4 and 6 of 27), and the 8 integer matrices with entries in -3..3 and K^T K = 2I (none has an integer inverse). Seven statement mutations fail to compile. Finite only: no claim about astrophysical black holes, Hawking radiation or the information problem. General fibre-size invariance is owed (OWE-10800).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (18)**: `readsBack_injective`, `no_readBack_of_merge`, `reversible_injective`, `readBack_after_step_iff`, `merge_keeps_mass`, `merge_merges`, `merge_not_injective`, `mass_keeping_not_injective`, `hadamard_twice`, `hadamard_injective`, `hadamard_no_integer_inverse`, `tangle_tangle`, `outside_after_tangle_merges`, `outside_after_tangle_no_readBack`, `outside_no_readBack`, `allStates_complete`, `fibres_after_tangle`, `full_report_readBack`
  - **Lean verification receipt**: `dag/derivations/12_black_holes/evidence/lean_receipts/report_fibre_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g07/tests/test_report_fibre.rs`, `code/rust/checks/checks_g09/tests/test_report_fibre_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_black_holes/der_12800_report_fibre.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/BlackHoles/ReportFibre.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-10800` · Fibre sizes of a report are kept by a reversible step on every finite carrier

- **Code**: `FINITE-HORIZON-FIBRE-SIZES` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-12802` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-12802. DER-12800 carries read-back existence across a reversible step for every carrier, but the count of states over each report value only on its four-state fixture (fibres_after_tangle); Rust checks the count for every bijection of 0..n with n at most 5. A Lean statement for every finite carrier (a complete duplicate-free list of states, a reversible step, a report with decidable equality on its values: the fibre of r after the step at b has as many states as the fibre of r at b) needs a permutation argument on lists that the core-only module does not carry.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the general fibre count.*
  - `DER-12800` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Fibre sizes are checked on the fixture and in Rust for n at most 5; the statement for every finite carrier stays owed.*
  - `DER-12802` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-10800 on every finite duplicate-free state list.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12802` (`DER-12802` (`BlackHoles.FibreSizeInvariance`: `mem_split`, `mem_append_of_mem_cons_ne`, `length_append_cons`, `nodup_sub_length_le`)). Retrieve `DER-12802` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-12802. DER-12800 carries read-back existence across a reversible step for every carrier, but the count of states over each report value only on its four-state fixture (fibres_after_tangle); Rust checks the count for every bijection of 0..n with n at most 5. A Lean statement for every finite carrier (a complete duplicate-free list of states, a reversible step, a report with decidable equality on its values: the fibre of r after the step at b has as many states as the fibre of r at b) needs a permutation argument on lists that the core-only module does not carry.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-12802`
  - **Lean verification receipt**: `see discharging node(s) `DER-12802``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-12802`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_black_holes/der_12800_report_fibre.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12802`. Retrieve `DER-12802` for its exact statement, terms, and evidence.

---

### `DER-12801` · Entropy versus minimal cut on one 20-qubit HaPPY patch: 340 equalities, 40 deficits of one, never above

- **Code**: `HAPPY-PATCH-ENTROPY-VS-MINCUT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Sciences/Physics/Relativity/HappyMincut.lean (core only, no imports, axiom propext only; moved unchanged from TFQM lean4/FrontierHappyMincut.lean at theory_of_finite_quantum_mechanics@d289fd1, node ADS-HAPPY-ENTROPY-MINCUT-TARGET; Milestone 8 sub-derivation 8.3). Terms: one central pentagon joined along its 5 edges to five outer pentagons, each a copy of the five-qubit code with its bulk leg in |0_L>; entropy of a boundary interval A as rank(G restricted to A) - |A| over GF(2), a formula for stabilizer states taken from the literature and not derived here; min cut as the least number of bonds separating A from its complement in the six-node star graph. By decide: the 20 boundary generators commute and have rank 20; of the 380 contiguous intervals, 340 have entropy equal to min cut, 40 have entropy one below min cut, and none is above. Rust rebuilds the patch from Pauli words, checks every operator of the patch against the 32-element group of one pentagon, checks entropy against the entropy of the complement, finds the min cut by search over all 64 side assignments, and reproduces 340 and 40; the deficits have lengths 8 to 12 and fall 8 per outer block. Five statement mutations fail to compile. The deficits are kept as controls: this is not an equality for every interval. The continuum RT formula stays imported and the toy-to-duality bridge stays open; nothing is claimed for larger patches.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `BlackHoles.HappyMincut` (`fm/lean/Sciences/Physics/Relativity/HappyMincut.lean`) and Rust implementation `code/rust/math/information_theory/information/happy_mincut.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Sciences/Physics/Relativity/HappyMincut.lean (core only, no imports, axiom propext only; moved unchanged from TFQM lean4/FrontierHappyMincut.lean at theory_of_finite_quantum_mechanics@d289fd1, node ADS-HAPPY-ENTROPY-MINCUT-TARGET; Milestone 8 sub-derivation 8.3). Terms: one central pentagon joined along its 5 edges to five outer pentagons, each a copy of the five-qubit code with its bulk leg in |0_L>; entropy of a boundary interval A as rank(G restricted to A) - |A| over GF(2), a formula for stabilizer states taken from the literature and not derived here; min cut as the least number of bonds separating A from its complement in the six-node star graph. By decide: the 20 boundary generators commute and have rank 20; of the 380 contiguous intervals, 340 have entropy equal to min cut, 40 have entropy one below min cut, and none is above. Rust rebuilds the patch from Pauli words, checks every operator of the patch against the 32-element group of one pentagon, checks entropy against the entropy of the complement, finds the min cut by search over all 64 side assignments, and reproduces 340 and 40; the deficits have lengths 8 to 12 and fall 8 per outer block. Five statement mutations fail to compile. The deficits are kept as controls: this is not an equality for every interval. The continuum RT formula stays imported and the toy-to-duality bridge stays open; nothing is claimed for larger patches.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `boundary_stabilizer_commutes_and_full_rank_20`, `happy_patch_380_intervals_entropy_vs_mincut`
  - **Lean verification receipt**: `dag/derivations/12_black_holes/evidence/lean_receipts/happy_mincut_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g07/tests/test_happy_mincut.rs`, `code/rust/checks/checks_g09/tests/test_happy_mincut_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_black_holes/der_12801_happy_mincut.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Sciences/Physics/Relativity/HappyMincut.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12802` · Milestone 8: Report-Fibre Cardinality, Collision-Pair, and Max-Multiplicity Invariance Across Reversible Steps on Every Finite Carrier

- **Code**: `BH-FIBRE-SIZE-INVARIANCE-ALL-FINITE-CARRIERS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/BlackHoles/FibreSizeInvariance.lean, discharges OWE-10800 on every finite duplicate-free state list: for any reversible step and any report with decidable output equality (plus optional visible relabelling), fibre sizes, collision-pair counts, and maximum fibre multiplicities are preserved at every report value, whereas a non-reversible merge strictly inflates collisions (4 to 28 on the 8-state fixture).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-12800` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *FibreSizeInvariance imports ReportFibre.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `BlackHoles.FibreSizeInvariance` (`fm/lean/Math/BlackHoles/FibreSizeInvariance.lean`) and Rust implementation `code/rust/math/information_theory/information/fibre_size_invariance.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/BlackHoles/FibreSizeInvariance.lean, discharges OWE-10800 on every finite duplicate-free state list: for any reversible step and any report with decidable output equality (plus optional visible relabelling), fibre sizes, collision-pair counts, and maximum fibre multiplicities are preserved at every report value, whereas a non-reversible merge strictly inflates collisions (4 to 28 on the 8-state fixture).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (13)**: `mem_split`, `mem_append_of_mem_cons_ne`, `length_append_cons`, `nodup_sub_length_le`, `nodup_filter`, `nodup_map_of_injective`, `reversible_pred_count_le`, `reversible_pred_count_eq`, `reversible_fibre_size_eq`, `reversible_beq_fibre_size_eq`, `allStates_nodup`, `tangle_preserves_any_bool_fibre`, `mergeBool_changes_fibre_size`
  - **Lean verification receipt**: `dag/derivations/12_black_holes/evidence/lean_receipts/fibre_size_invariance_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, `code/rust/checks/checks_g07/tests/test_black_holes_and_phi1_m8_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/BlackHoles/FibreSizeInvariance.lean`; no unconstructed continuum or external physical closure is claimed.

