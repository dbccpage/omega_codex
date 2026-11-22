# Stage 08 · Finite-to-Continuum Monograph & Dyadic/Cyclotomic Towers

- **Folder Path**: `dag/derivations/08_finite_to_continuum/`
- **Place in the Derivation**: Rung 5–6 (Dyadic character stabilization, cyclotomic charts, Neville extrapolation, and discretization defect bounds)
- **Canonical Reading Entry**: [`dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md`](ftc_finite_to_continuum.md)
- **Primary DAG Claims**: 5 (`OWED`: 5)
- **Total Referencing DAG Claims**: 14

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_174_ftc_finite_cyclic_pontryagin_duality.md` in `08_finite_to_continuum` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_174_ftc_finite_cyclic_pontryagin_duality.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `63` tracked files in `dag/derivations/08_finite_to_continuum/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 27 |
| `executable_check` | 1 |
| `receipt` | 15 |
| `source_material` | 20 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 59 |
| `historical_intake` | 4 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 9 |
| `DISCHARGED_PROOF_OBLIGATION` | 2 |
| `OWED` | 10 |
| `SUPPORT_ARTIFACT` | 42 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **5** DAG claims (`OWED`: 5; status breakdown: `DISCHARGED_PROOF_OBLIGATION`: 3, `OPEN_PROOF_OBLIGATION`: 1, `PRICED_PROOF_OBLIGATION`: 1). Each claim below answers the five canonical questions on its declared `holds_on` terms:

### `OWE-47` · Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction

- **Code**: `FTC-INTEGER-SELECTION-ON-DYADIC-DUAL` · **Bucket**: `OWED` · **Status Detail**: `PRICED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `dyadic_integer_thread_selection_terms`, `integer_thread_discrete_topology_terms`
- **1. Statement and Terms (`holds_on`)**:
  The discrete starting group still needs subgroup selection and a change of topology. DER-16110 establishes the other route on the ordinary real-analysis host. Historical obligation: OWED: Discrete-route terms (a1) dyadic_integer_thread_selection_terms and (a2) integer_thread_discrete_topology_terms are priced as NEEDED by DER-14703 (WitnessedDifference.DyadicThreadTopologyPrices: Thread abelian group, intThread injective subgroup embedding vs thirdThread prefix-indistinguishable non-integer witness not_isIntegerThread_thirdThread and thirdThread_prefix_indistinguishable, and TwoAdicContinuous vs DiscreteContinuous modular characters showing twoAdicContinuous_mod3_trivial while mod3Generator fails TwoAdicContinuous, replayed across M = 1..=16 with 48 2-adic vs 136 discrete characters); route (b) topological circle U(1) completion remains open. Three constructions must be kept apart. (a) Discrete route. For the discrete Pruefer group A = Z[1/2]/Z, the direct limit of the dyadic tower, the dual is the compact group of compatible character threads, the 2-adic integers Z_2, and the dual of Z_2 is A again, not U(1). The integer threads form a proper subgroup Z of Z_2; DER-177 carries that the inverse-of-three thread is a thread of no integer while every finite prefix of it agrees with a natural number, so the finite tower alone does not pick out Z. Reaching U(1) from here takes two separate terms. (a1) Selection (dyadic_integer_thread_selection_terms): choose the subgroup Z of Z_2. Selected, Z carries the 2-adic topology it inherits, in which the subgroups 2^n Z are the neighbourhoods of 0 and Z is dense in Z_2. A character chi of Z is continuous there exactly when chi(2^n) = chi(1)^(2^n) tends to 1, that is, when chi(1) is a root of unity of order a power of 2 (write chi(1) = exp(2 pi i t): for t = m / 2^k, chi is trivial on 2^k Z; for t not a dyadic rational the binary digits of t change infinitely often, and at each change, digits n + 1 and n + 2 differing, the fractional part of 2^n t lies in [1/4, 3/4], so chi(2^n) stays away from 1); so the continuous dual of the selected Z is A again, and selection alone changes no dual. (a2) Retopologization (integer_thread_discrete_topology_terms): give the selected Z the discrete topology. Every character is then continuous, and the dual is U(1). This step, not the selection, produces the circle, and it does not follow from (a1). (b) Topological route. Give A the topology it inherits as the dyadic roots of unity inside the circle. A continuous character of A is uniformly continuous on a dense subgroup and extends to the completion U(1), so the continuous characters are indexed by Z. But A with this topology is not locally compact, so the reflexivity of locally compact Pontryagin duality does not apply to A: the dual of the discrete Z is the completion U(1), not A. Owed for (b): the topology, the characterization of the continuous characters as Z, and the completion of A to U(1) with its relation to the dual of Z. Reading the dual as Z and its dual as U(1) is therefore a priced input on either route, and on the discrete route it costs both (a1) and (a2). Written argument: atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md sections 3-4 and lane_e_character_duality_completion.md.
  *Terms required*: `dyadic_integer_thread_selection_terms`, `integer_thread_discrete_topology_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-177` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the inverse-of-three thread is a dual thread of no integer, so integer selection is a priced input*
  - `DER-16110` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16110 answers the stated obligation on the documented domain.*
- **3. Argument, Construction, or Counterexample**:
  Priced bridge obligation (`status_detail: PRICED_PROOF_OBLIGATION`). Defines or prices the explicit bridge terms (`dyadic_integer_thread_selection_terms`, `integer_thread_discrete_topology_terms`) required by conditional downstream results, paired with separating countermodels when those terms are omitted: The discrete starting group still needs subgroup selection and a change of topology. DER-16110 establishes the other route on the ordinary real-analysis host. Historical obligation: OWED: Discrete-route terms (a1) dyadic_integer_thread_selection_terms and (a2) integer_thread_discrete_topology_terms are priced as NEEDED by DER-14703 (WitnessedDifference.DyadicThreadTopologyPrices: Thread abelian group, intThread injective subgroup embedding vs thirdThread prefix-indistinguishable non-integer witness not_isIntegerThread_thirdThread and thirdThread_prefix_indistinguishable, and TwoAdicContinuous vs DiscreteContinuous modular characters showing twoAdicContinuous_mod3_trivial while mod3Generator fails TwoAdicContinuous, replayed across M = 1..=16 with 48 2-adic vs 136 discrete characters); route (b) topological circle U(1) completion remains open. Three constructions must be kept apart. (a) Discrete route. For the discrete Pruefer group A = Z[1/2]/Z, the direct limit of the dyadic tower, the dual is the compact group of compatible character threads, the 2-adic integers Z_2, and the dual of Z_2 is A again, not U(1). The integer threads form a proper subgroup Z of Z_2; DER-177 carries that the inverse-of-three thread is a thread of no integer while every finite prefix of it agrees with a natural number, so the finite tower alone does not pick out Z. Reaching U(1) from here takes two separate terms. (a1) Selection (dyadic_integer_thread_selection_terms): choose the subgroup Z of Z_2. Selected, Z carries the 2-adic topology it inherits, in which the subgroups 2^n Z are the neighbourhoods of 0 and Z is dense in Z_2. A character chi of Z is continuous there exactly when chi(2^n) = chi(1)^(2^n) tends to 1, that is, when chi(1) is a root of unity of order a power of 2 (write chi(1) = exp(2 pi i t): for t = m / 2^k, chi is trivial on 2^k Z; for t not a dyadic rational the binary digits of t change infinitely often, and at each change, digits n + 1 and n + 2 differing, the fractional part of 2^n t lies in [1/4, 3/4], so chi(2^n) stays away from 1); so the continuous dual of the selected Z is A again, and selection alone changes no dual. (a2) Retopologization (integer_thread_discrete_topology_terms): give the selected Z the discrete topology. Every character is then continuous, and the dual is U(1). This step, not the selection, produces the circle, and it does not follow from (a1). (b) Topological route. Give A the topology it inherits as the dyadic roots of unity inside the circle. A continuous character of A is uniformly continuous on a dense subgroup and extends to the completion U(1), so the continuous characters are indexed by Z. But A with this topology is not locally compact, so the reflexivity of locally compact Pontryagin duality does not apply to A: the dual of the discrete Z is the completion U(1), not A. Owed for (b): the topology, the characterization of the continuous characters as Z, and the completion of A to U(1) with its relation to the dual of Z. Reading the dual as Z and its dual as U(1) is therefore a priced input on either route, and on the discrete route it costs both (a1) and (a2). Written argument: atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md sections 3-4 and lane_e_character_duality_completion.md.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/FTC_OWED.md`, `dag/derivations/08_spine/der_14700_relativity_stage7.md`, `dag/derivations/08_spine/ready_obligations_2026_11_20.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Priced bridge obligation (`bucket: OWED`, `status_detail: PRICED_PROOF_OBLIGATION`). Supplies the priced term(s) (`dyadic_integer_thread_selection_terms`, `integer_thread_discrete_topology_terms`) to conditional downstream derivations; discharging the bridge unconditionally requires a constructive derivation of `dyadic_integer_thread_selection_terms`, `integer_thread_discrete_topology_terms` from weaker upstream terms.

---

### `OWE-48` · Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]

- **Code**: `FTC-CIRCLE-DUAL-AND-HAAR-INTEGRAL` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `circle_haar_integral_terms`
- **1. Statement and Terms (`holds_on`)**:
  OWED: The circle group U(1), its characters e_k, the normalized Haar measure, and the integral of e_k equal to 1 for k = 0 and 0 otherwise, as the value that the normalized dyadic sums of DER-176 and the normalized finite sums of DER-175 take. Carried today only in the Mathlib-dependent legacy file atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean (finiteCircleAverage_eq_haar, dyadic_character_haar_limit), which this repository's core-only Lean cannot import. Discharge: a statement over a declared analysis host with the circle and its measure supplied, plus the identification with the finite sums of DER-176. Admission: circle_haar_integral_terms.
  *Terms required*: `circle_haar_integral_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-175` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the normalized finite sums are the finite side of the Haar integral of characters*
  - `DER-176` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the normalized dyadic sums take the value [k = 0] owed as the Haar integral*
  - `OWE-49` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *a primitive root tower is the algebraic side of the circle characters*
  - `OWE-47` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the integers selected by OWE-47 and given the discrete topology (OWE-47 a2) have the circle as their dual*
  - `OWE-120` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the circle and the integral of its characters are the target of the phase for a real action.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`circle_haar_integral_terms`) required to resolve it: OWED: The circle group U(1), its characters e_k, the normalized Haar measure, and the integral of e_k equal to 1 for k = 0 and 0 otherwise, as the value that the normalized dyadic sums of DER-176 and the normalized finite sums of DER-175 take. Carried today only in the Mathlib-dependent legacy file atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean (finiteCircleAverage_eq_haar, dyadic_character_haar_limit), which this repository's core-only Lean cannot import. Discharge: a statement over a declared analysis host with the circle and its measure supplied, plus the identification with the finite sums of DER-176. Admission: circle_haar_integral_terms.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/FTC_OWED.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`circle_haar_integral_terms`) plus a source-bound verification receipt.

---

### `OWE-49` · A Scalar Ring with a Primitive 2^n-th Root of Unity for Every n

- **Code**: `FTC-PRIMITIVE-DYADIC-ROOT-TOWER` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16216` · **Holds On (`holds_on`)**: `primitive_dyadic_root_tower_terms`
- **1. Statement and Terms (`holds_on`)**:
  OWED: DER-176 takes a primitive 2^n-th root at each level as a hypothesis, and over the integers no level n >= 2 has one (no_integer_dyadic_root). Owed: one exact scalar ring without zero divisors carrying a compatible family zeta_n with zeta_(n+1)^2 = zeta_n, primitive at every level. A constructive route: the cyclotomic quotients Z[x]/(x^(2^(n-1)) + 1) with x as zeta_n, and their direct limit, with the absence of zero divisors shown for each quotient. Discharge: a core-only Lean construction meeting the PrimitiveRoot structure of DER-176 at every n. Admission: primitive_dyadic_root_tower_terms. Reconstruction: The derivation records the mathematical argument, its domain, and the remaining formal requirements. Reconstruction: DER-16216 checks the following result. Starting in the five-element field, adjoining successive square roots of an anisotropic parameter doubles the order at each stage. The constructive direct limit of the injective extensions is one commutative scalar domain and satisfies the PrimitiveRoot and DyadicRoots interfaces of DER-176 at every level.
  *Terms required*: `primitive_dyadic_root_tower_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-176` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the primitive root at each level is a hypothesis of every statement*
  - `DER-343` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *integer phases with a positive full turn are 1 and -1; a carrier with a primitive root for larger n is owed.*
  - `DER-344` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the composition law is stated for every carrier, but only the sign is constructed; the quadratic law at odd n needs a carrier with a primitive root.*
  - `DER-347` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the law is stated for any element with a full turn; carriers are built only for three and four units, and a primitive root for general n is owed.*
  - `DER-16216` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *An exact domain with compatible primitive dyadic roots on the stated carrier.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`primitive_dyadic_root_tower_terms`) by `DER-16216` (`DER-16216` (`FiniteToContinuum.DyadicTower`: `same`, `add_a`, `add_b`, `mul_a`)). Retrieve `DER-16216` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: OWED: DER-176 takes a primitive 2^n-th root at each level as a hypothesis, and over the integers no level n >= 2 has one (no_integer_dyadic_root). Owed: one exact scalar ring without zero divisors carrying a compatible family zeta_n with zeta_(n+1)^2 = zeta_n, primitive at every level. A constructive route: the cyclotomic quotients Z[x]/(x^(2^(n-1)) + 1) with x as zeta_n, and their direct limit, with the absence of zero divisors shown for each quotient. Discharge: a core-only Lean construction meeting the PrimitiveRoot structure of DER-176 at every n. Admission: primitive_dyadic_root_tower_terms. Reconstruction: The derivation records the mathematical argument, its domain, and the remaining formal requirements. Reconstruction: DER-16216 checks the following result. Starting in the five-element field, adjoining successive square roots of an anisotropic parameter doubles the order at each stage. The constructive direct limit of the injective extensions is one commutative scalar domain and satisfies the PrimitiveRoot and DyadicRoots interfaces of DER-176 at every level.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16216`
  - **Lean verification receipt**: `see discharging node(s) `DER-16216``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16216`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/FTC_OWED.md`, `dag/derivations/08_spine/obligation_derivations/algebra.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`primitive_dyadic_root_tower_terms`) by `DER-16216`. Retrieve `DER-16216` for its exact statement, terms, and evidence.

---

### `OWE-50` · Declared Regularity Constants: a Bound on the Defect or Remainder of an Observable

- **Code**: `FTC-DECLARED-REGULARITY-CONSTANTS` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16203` · **Holds On (`holds_on`)**: `declared_regularity_constant_terms`
- **1. Statement and Terms (`holds_on`)**:
  OWED: The defect carriers of DER-180 enclose the exact value only when the declared constant C bounds the defect (for the trapezoid rule, M2 bounds |f''|), and the Neville output of DER-181 is a limit only when the data have a polynomial finite-size expansion with a bounded remainder. Neither is derived for any observable of the programme; the source modules supply them as constructor arguments. Discharge: for a named observable, a statement of its regularity bound, or a finite certificate of the constant, with the understated-constant countermodel of DER-180 showing it is needed. Admission: declared_regularity_constant_terms. Reconstruction: DER-16203 checks the following result. On lists of nontrivial dependencies, the superkey test implies the superkey-or-prime test. Equal event lists replay identically from each common state. For the named axis energy the quadratic trapezoid curvature budget 2 works on every grid and 1 fails.
  *Terms required*: `declared_regularity_constant_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-180` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the enclosure holds only when the declared constant is a true bound*
  - `DER-181` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the extrapolant is a limit only under a polynomial expansion with bounded remainder*
  - `DER-16203` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *BCNF implication, deterministic replay and square-readout curvature on the stated carrier.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`declared_regularity_constant_terms`) by `DER-16203` (`DER-16203` (`WitnessedDifference.ContractCorrespondence`: `equal_history_replay`, `bcnf_implies_3nf`, `axis_energy_quadrature`)). Retrieve `DER-16203` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: OWED: The defect carriers of DER-180 enclose the exact value only when the declared constant C bounds the defect (for the trapezoid rule, M2 bounds |f''|), and the Neville output of DER-181 is a limit only when the data have a polynomial finite-size expansion with a bounded remainder. Neither is derived for any observable of the programme; the source modules supply them as constructor arguments. Discharge: for a named observable, a statement of its regularity bound, or a finite certificate of the constant, with the understated-constant countermodel of DER-180 showing it is needed. Admission: declared_regularity_constant_terms. Reconstruction: DER-16203 checks the following result. On lists of nontrivial dependencies, the superkey test implies the superkey-or-prime test. Equal event lists replay identically from each common state. For the named axis energy the quadratic trapezoid curvature budget 2 works on every grid and 1 fails.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16203`
  - **Lean verification receipt**: `see discharging node(s) `DER-16203``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16203`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/FTC_OWED.md`, `dag/derivations/08_spine/obligation_derivations/geometry.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`declared_regularity_constant_terms`) by `DER-16203`. Retrieve `DER-16203` for its exact statement, terms, and evidence.

---

### `OWE-3262` · Certified M2 bound for polynomial integrands on [0,1]: m2_bound = sum_{j>=2} j(j-1)|c_j|; certified …

- **Code**: `INTAKE-3262` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16382` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16382. Recovered claim (medium value): Certified M2 bound for polynomial integrands on [0,1]: m2_bound = sum_{j>=2} j(j-1)|c_j|; certified trapezoid carriers enclose exact integral for N=1..64 on x^2,x^3,x^4,x^3-x^2 (256 checks) Read in dag/derivations/08_finite_to_continuum/integration_2026-11-11/REPORT.md (sha256 5bd23d8f7211), Fourth review, Certified M2. A check exists (code/rust/src/checks/checks_g03/src/ftc_defect.rs:m2_bound/trapezoid_certified) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-180` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-180.*
  - `DER-16382` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16382` (`DER-16382` (`Reasoning.ExactFixtures`: `polynomial_grid_enclosures`, `wrong_integral_refused`)). Retrieve `DER-16382` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16382. Recovered claim (medium value): Certified M2 bound for polynomial integrands on [0,1]: m2_bound = sum_{j>=2} j(j-1)|c_j|; certified trapezoid carriers enclose exact integral for N=1..64 on x^2,x^3,x^4,x^3-x^2 (256 checks) Read in dag/derivations/08_finite_to_continuum/integration_2026-11-11/REPORT.md (sha256 5bd23d8f7211), Fourth review, Certified M2. A check exists (code/rust/src/checks/checks_g03/src/ftc_defect.rs:m2_bound/trapezoid_certified) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16382`
  - **Lean verification receipt**: `see discharging node(s) `DER-16382``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16382`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/REPORT.md`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16382`. Retrieve `DER-16382` for its exact statement, terms, and evidence.

