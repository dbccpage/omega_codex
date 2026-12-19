# Claim Ledger · Open Obligation Dossier · OWE-10 Infinite/Continuum Completion (`N23`/`N25`/`N26`)

- **Folder Path**: `dag/derivations/owe_10_carriers_and_completion/`
- **Place in the Derivation**: Rung 5–6 open completion obligation dossier (`OWE-10`)
- **Canonical Reading Entry**: [`dag/derivations/owe_10_carriers_and_completion/README.md`](README.md)
- **Naming Rule**: Open-obligation dossier directory `owe_<id>_<subject_slug>/README.md` (for example, `owe_10_carriers_and_completion/README.md` for `OWE-10`), keeping the obligation statement, candidate terms, and discharge criteria in one canonical dossier. (concrete example: `c4_reachable_lifts.md`)
- **Primary DAG Claims Covered**: 1 (`OWED`: 1; status details: `OPEN_PROOF_OBLIGATION`: 1)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 5 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 5 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/owe_10_carriers_and_completion/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `OWE-10` · Profile Preorder, Unconditional Closure, and Continuum Completeness Bridge (N23, N25, N26)

- **Code**: `N23-N26-PROFILE-PREORDER-AND-CONTINUUM-ADMISSION` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `infinite_completion_terms`
- **1. Statement and Terms (`holds_on`)**:
  OWED: In fm/lean/Math/Algebra/LocalGlobalObstruction.lean (DER-13 and DER-30), fm/lean/Math/WitnessedDifference/HigherSimplicialCohomology.lean (DER-55), fm/lean/WitnessedDifference/DyadicPresentation.lean (DER-67), and fm/lean/WitnessedDifference/BridgeObligationReductions.lean (DER-56), triangle, tetrahedron, and 4-simplex pentachoron coboundaries satisfy d_{k+1} o d_k = 0, cocycles on Delta^2, Delta^3, and Delta^4 are coboundaries via explicit rooted primitives (triangle_f2_exact_iff, triangle_int_exact_iff, tet_int_exact_iff, pentachoron_3cocycle_exact_iff), primal-dual L1 minimum defect is certified on both Delta^2 and hollow dDelta^3 ~= S^2 (triangle_l1_strong_duality_attained, hollow_tet_exact_2cochain_iff_bianchi_zero, hollow_tet_l1_strong_duality), for any coarse modulus 0 < N, base residue a < N, and finer residue b < 2*N the projective fiber b % N = a splits into b = a or b = a + N with half-carrier branch selection (b < N vs. N <= b) uniquely fixing the lift (dyadic_projective_step_fiber_dichotomy_and_selection), advancing from modulus N to 2*N separates a from a + N (projective_tower_truncation_cannot_separate_subgrid_shifts), and a finite carrier of size V supports non-degenerate k-simplices up to dimension d iff d + 1 <= V (simplicial_dimension_carrier_threshold_vs_two_point_obstruction). Conversely, coarse projection modulo N collides a and a + N without the half-carrier branch bit, any observable factoring through finite truncation x % N assigns identical values to x and x + k*N for 0 < k, V = 2 (Bool) admits no pairwise-distinct vertex triple, and V = 3 (Fin 3) admits no pairwise-distinct 4-tuple, keeping multi-vertex carrier multiplicity beyond V = 2/3 and infinite projective/continuum completion explicit owed admissions.
  *Terms required*: `infinite_completion_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-08` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Additive/archimedean magnitudes motivate the continuum completeness admission.*
  - `DER-30` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Explicit rooted cochain primitives and L1 strong duality on Delta^2/Delta^3 narrow OWE-10 to endogenous simplicial complex emergence*
  - `DER-55` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Exactness on Delta^4 and L1 strong duality on dDelta^3 ~= S^2 narrow OWE-10 to endogenous carrier emergence and continuum completion.*
  - `DER-56` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Projective dyadic step fiber selection, sub-grid truncation indistinguishability, and simplicial vertex carrier thresholds isolate carrier multiplicity and infinite completion for OWE-10.*
  - `DER-58` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *DER-58 formalizes constructive reductions and boundary certificates motivating OWE-10.*
  - `DER-67` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *DER-67 formalizes constructive reductions and boundary certificates motivating OWE-10.*
  - `OWE-47` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *integer selection on the dyadic dual is one face of the continuum completion admission*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`infinite_completion_terms`) required to resolve it: OWED: In fm/lean/Math/Algebra/LocalGlobalObstruction.lean (DER-13 and DER-30), fm/lean/Math/WitnessedDifference/HigherSimplicialCohomology.lean (DER-55), fm/lean/WitnessedDifference/DyadicPresentation.lean (DER-67), and fm/lean/WitnessedDifference/BridgeObligationReductions.lean (DER-56), triangle, tetrahedron, and 4-simplex pentachoron coboundaries satisfy d_{k+1} o d_k = 0, cocycles on Delta^2, Delta^3, and Delta^4 are coboundaries via explicit rooted primitives (triangle_f2_exact_iff, triangle_int_exact_iff, tet_int_exact_iff, pentachoron_3cocycle_exact_iff), primal-dual L1 minimum defect is certified on both Delta^2 and hollow dDelta^3 ~= S^2 (triangle_l1_strong_duality_attained, hollow_tet_exact_2cochain_iff_bianchi_zero, hollow_tet_l1_strong_duality), for any coarse modulus 0 < N, base residue a < N, and finer residue b < 2*N the projective fiber b % N = a splits into b = a or b = a + N with half-carrier branch selection (b < N vs. N <= b) uniquely fixing the lift (dyadic_projective_step_fiber_dichotomy_and_selection), advancing from modulus N to 2*N separates a from a + N (projective_tower_truncation_cannot_separate_subgrid_shifts), and a finite carrier of size V supports non-degenerate k-simplices up to dimension d iff d + 1 <= V (simplicial_dimension_carrier_threshold_vs_two_point_obstruction). Conversely, coarse projection modulo N collides a and a + N without the half-carrier branch bit, any observable factoring through finite truncation x % N assigns identical values to x and x + k*N for 0 < k, V = 2 (Bool) admits no pairwise-distinct vertex triple, and V = 3 (Fin 3) admits no pairwise-distinct 4-tuple, keeping multi-vertex carrier multiplicity beyond V = 2/3 and infinite projective/continuum completion explicit owed admissions.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/01_pregenesis/foundation_notes/research_map.md`, `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/5_unrecognised_forcing.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`infinite_completion_terms`) plus a source-bound verification receipt.
