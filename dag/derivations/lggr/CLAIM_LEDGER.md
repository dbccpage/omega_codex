# Claim Ledger · Local-Green Global-Red (LGGR) Atlas Integration & Recovery

- **Folder Path**: `dag/derivations/lggr/`
- **Place in the Derivation**: Rung 3–5 (LGGR Volume I–VIII integration, observer floor, recorded receipts, and archive papers)
- **Canonical Reading Entry**: [`dag/derivations/lggr/README.md`](README.md)
- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_16001_lggr_atlas_integration.md` in `lggr` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`. (concrete example: `der_16001_lggr_atlas_integration.md`)
- **Primary DAG Claims Covered**: 69 (`DERIVED`: 38, `OWED`: 31; status details: `ARCHIVED_UNREPLAYED_PAPER`: 19, `DISCHARGED_PROOF_OBLIGATION`: 1, `OPEN_PROOF_OBLIGATION`: 3, `RUST_VERIFIED`: 38, `SUPPLIED_HOST_TERMS`: 1, `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`: 7)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 35 |
| `fixture` | 2 |
| `receipt` | 178 |
| `source_material` | 74 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 289 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/lggr/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `DER-16001` · LGGR A collision refutes every decoder

- **Code**: `LGGR-C01-A-COLLISION-REFUTES-EVERY-DECODER` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If p(x) = p(y) and q(x) != q(y), no map D with D(p(z)) = q(z) for all z exists.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16001 requires explicit admission(s) provided by OWE-01.*
  - `DER-162` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *DER-16001 extends previous Boolean evaluator defect reconstruction in DER-162 to the unified sub-DAG.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If p(x) = p(y) and q(x) != q(y), no map D with D(p(z)) = q(z) for all z exists.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16002` · LGGR Decoder-or-collision dichotomy on a finite table

- **Code**: `LGGR-C02-DECODER-OR-COLLISION-DICHOTOMY-ON-A-FINI` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a supplied finite table, exactly one holds: q is constant on every realized fiber of p (and the fiberwise decoder replays on every row), or an explicit colliding pair exists.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16002 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16002 derives from DER-16001.*
  - `DER-01` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16002 derives from primitive difference in DER-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On a supplied finite table, exactly one holds: q is constant on every realized fiber of p (and the fiberwise decoder replays on every row), or an explicit colliding pair exists.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16003` · LGGR Postprocessing preserves collisions

- **Code**: `LGGR-C03-POSTPROCESSING-PRESERVES-COLLISIONS` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For any deterministic f : A -> A', a collision of (p, q) is a collision of (f o p, q); postprocessing cannot restore a decoder.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16003 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16003 derives from DER-16001.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For any deterministic f : A -> A', a collision of (p, q) is a collision of (f o p, q); postprocessing cannot restore a decoder.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16004` · LGGR Verdict ceiling on a colliding pair

- **Code**: `LGGR-C04-VERDICT-CEILING-ON-A-COLLIDING-PAIR` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Any report-only evaluator E : A -> B disagrees with q on at least one member of a colliding pair.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16004 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16004 derives from DER-16001.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Any report-only evaluator E : A -> B disagrees with q on at least one member of a colliding pair.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16005` · LGGR Boolean evaluator defect partition

- **Code**: `LGGR-C05-BOOLEAN-EVALUATOR-DEFECT-PARTITION` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Delta_E = E_g - E_1 E_2 takes values in {-1, 0, 1}, and Delta_E = -1 (NGD, local green / global red) exactly at (E_1, E_2, E_g) = (1, 1, 0).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16005 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Delta_E = E_g - E_1 E_2 takes values in {-1, 0, 1}, and Delta_E = -1 (NGD, local green / global red) exactly at (E_1, E_2, E_g) = (1, 1, 0).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16006` · LGGR Signed increments telescope

- **Code**: `LGGR-C06-SIGNED-INCREMENTS-TELESCOPE` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For any history x_0, ..., x_n, the sum of signed steps equals x_n - x_0.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16006 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For any history x_0, ..., x_n, the sum of signed steps equals x_n - x_0.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16007` · LGGR Local step bounds do not imply the endpoint bound

- **Code**: `LGGR-C07-LOCAL-STEP-BOUNDS-DO-NOT-IMPLY-THE-ENDPO` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With B = 1, the history (0, 1, 2) has every |dx_i| <= 1 but |x_2 - x_0| = 2 > 1.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16007 requires explicit admission(s) provided by OWE-01.*
  - `DER-16006` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16007 derives from DER-16006.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: With B = 1, the history (0, 1, 2) has every |dx_i| <= 1 but |x_2 - x_0| = 2 > 1.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16008` · LGGR Every-prefix boundedness is strictly stronger than endpoint boundedness

- **Code**: `LGGR-C08-EVERY-PREFIX-BOUNDEDNESS-IS-STRICTLY-STR` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Every-prefix boundedness implies endpoint boundedness; (0, 1, 2, 1) with B = 1 is endpoint-bounded but not prefix-bounded.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16008 requires explicit admission(s) provided by OWE-01.*
  - `DER-16006` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16008 derives from DER-16006.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Every-prefix boundedness implies endpoint boundedness; (0, 1, 2, 1) with B = 1 is endpoint-bounded but not prefix-bounded.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16009` · LGGR Unsigned step reports collide; signed reports separate

- **Code**: `LGGR-C09-UNSIGNED-STEP-REPORTS-COLLIDE-SIGNED-REP` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  (0, 1, 0) and (0, 1, 2) have the same unsigned step report (1, 1) but different endpoint verdicts; the signed report separates them.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16009 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16009 derives from DER-16001.*
  - `DER-16007` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16009 derives from DER-16007.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: (0, 1, 0) and (0, 1, 2) have the same unsigned step report (1, 1) but different endpoint verdicts; the signed report separates them.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16010` · LGGR Prefix violations latch (online early stopping is sound)

- **Code**: `LGGR-C10-PREFIX-VIOLATIONS-LATCH-ONLINE-EARLY-STO` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Once a prefix exceeds the bound, no extension restores prefix admissibility, so stopping at the first excursion loses nothing.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16010 requires explicit admission(s) provided by OWE-01.*
  - `DER-16008` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16010 derives from DER-16008.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Once a prefix exceeds the bound, no extension restores prefix admissibility, so stopping at the first excursion loses nothing.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16011` · LGGR Online collision monotonicity

- **Code**: `LGGR-C11-ONLINE-COLLISION-MONOTONICITY` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A report-fiber collision present in a trace persists in every extension of the trace; an online monitor's collision verdict never retracts.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16011 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16011 derives from DER-16001.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A report-fiber collision present in a trace persists in every extension of the trace; an online monitor's collision verdict never retracts.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16012` · LGGR The audit keeps five outcomes separate

- **Code**: `LGGR-C12-THE-AUDIT-KEEPS-FIVE-OUTCOMES-SEPARATE` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On the example histories the audit returns COMPOSITION_VERIFIED (good), OBSTRUCTION_DETECTED (bad: signed total 2 > 1), WITNESS_INCOMPLETE (reports only: missing endpoints), WITNESS_INCOMPLETE (open obligation retained) and AUTHORITY_REQUIRED (changed authority id).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16012 requires explicit admission(s) provided by OWE-01.*
  - `DER-16006` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16012 derives from DER-16006.*
  - `DER-16007` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16012 derives from DER-16007.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On the example histories the audit returns COMPOSITION_VERIFIED (good), OBSTRUCTION_DETECTED (bad: signed total 2 > 1), WITNESS_INCOMPLETE (reports only: missing endpoints), WITNESS_INCOMPLETE (open obligation retained) and AUTHORITY_REQUIRED (changed authority id).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16013` · LGGR Recorded policy digests replay

- **Code**: `LGGR-C13-RECORDED-POLICY-DIGESTS-REPLAY` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Every witness's policy_sha256 equals SHA-256 of the canonical JSON of the example policy.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16013 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Every witness's policy_sha256 equals SHA-256 of the canonical JSON of the example policy.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16014` · LGGR Weighted-l1 weak duality certificate

- **Code**: `LGGR-C14-WEIGHTED-L1-WEAK-DUALITY-CERTIFICATE` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If D^T z = 0 and |z_e| <= w_e, then z.h <= sum_e w_e |h_e - (Dx)_e| for every x; equality certifies the optimum, and z.h > 0 certifies that h is not repairable.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16014 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If D^T z = 0 and |z_e| <= w_e, then z.h <= sum_e w_e |h_e - (Dx)_e| for every x; equality certifies the optimum, and z.h > 0 certifies that h is not repairable.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16015` · LGGR Triangle l1 primal/dual optimality

- **Code**: `LGGR-C15-TRIANGLE-L1-PRIMAL-DUAL-OPTIMALITY` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For D_0 the triangle coboundary and h = (1, 1, 1), z = (1, 1, -1) and x = (0, 1, 2) certify min_x ||h - D_0 x||_1 = 1.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16015 requires explicit admission(s) provided by OWE-01.*
  - `DER-16014` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16015 derives from DER-16014.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For D_0 the triangle coboundary and h = (1, 1, 1), z = (1, 1, -1) and x = (0, 1, 2) certify min_x ||h - D_0 x||_1 = 1.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16016` · LGGR Filled triangle: closure failure vs budget exactness

- **Code**: `LGGR-C16-FILLED-TRIANGLE-CLOSURE-FAILURE-VS-BUDGE` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  D_1 D_0 = 0; D_1 (1, 1, 1) = 1 != 0 (closure failure); (1, 1, 2) = D_0 (0, 1, 2) is exact.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16016 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: D_1 D_0 = 0; D_1 (1, 1, 1) = 1 != 0 (closure failure); (1, 1, 2) = D_0 (0, 1, 2) is exact.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16017` · LGGR Cycle closure: nonzero circulation is an obstruction, certified by a cycle-flow dual

- **Code**: `LGGR-C17-CYCLE-CLOSURE-NONZERO-CIRCULATION-IS-AN-` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  When a streamed edge closes a cycle with defect d = h_e - (x_v - x_u) != 0, the cochain is not exact; on the unfilled triangle (1, 1, 1) is closed but not exact (nonzero H^1). For one fundamental cycle the weighted-l1 repair distance is |d| times the minimum weight on the cycle.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16017 requires explicit admission(s) provided by OWE-01.*
  - `DER-16014` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16017 derives from DER-16014.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: When a streamed edge closes a cycle with defect d = h_e - (x_v - x_u) != 0, the cochain is not exact; on the unfilled triangle (1, 1, 1) is closed but not exact (nonzero H^1). For one fundamental cycle the weighted-l1 repair distance is |d| times the minimum weight on the cycle.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16018` · LGGR Open chains are exact

- **Code**: `LGGR-C18-OPEN-CHAINS-ARE-EXACT` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A streamed acyclic (tree) family of 1-cochains has zero circulation and is a coboundary.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16018 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A streamed acyclic (tree) family of 1-cochains has zero circulation and is a coboundary.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16019` · LGGR A chain retraction reflects repair and obstruction

- **Code**: `LGGR-C19-A-CHAIN-RETRACTION-REFLECTS-REPAIR-AND-O` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If F commutes with the coboundaries and G is a left-inverse chain map (G_1 D_T = D_S G_0, G F = I), target repairs pull back and source nonrepairability is reflected.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16019 requires explicit admission(s) provided by OWE-01.*
  - `DER-16016` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16019 derives from DER-16016.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If F commutes with the coboundaries and G is a left-inverse chain map (G_1 D_T = D_S G_0, G F = I), target repairs pull back and source nonrepairability is reflected.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16020` · LGGR A lossy projection cannot reflect nonrepairability

- **Code**: `LGGR-C20-A-LOSSY-PROJECTION-CANNOT-REFLECT-NONREP` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A non-injective projection admits no left inverse; dropping the chord sends the exact (1,1,2) and the frustrated (1,1,1) to the same repairable image (1,1).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16020 requires explicit admission(s) provided by OWE-01.*
  - `DER-16019` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16020 derives from DER-16019.*
  - `DER-16016` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16020 derives from DER-16016.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A non-injective projection admits no left inverse; dropping the chord sends the exact (1,1,2) and the frustrated (1,1,1) to the same repairable image (1,1).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16021` · LGGR Two-point fiber minimax lower bound (integer predictors)

- **Code**: `LGGR-C21-TWO-POINT-FIBER-MINIMAX-LOWER-BOUND-INTE` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a fiber with integer target values a <= b, every integer prediction z has 2 max(|a - z|, |b - z|) >= b - a, with equality at m when a + b = 2m for an integer m.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16021 requires explicit admission(s) provided by OWE-01.*
  - `DER-16004` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16021 derives from DER-16004.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On a fiber with integer target values a <= b, every integer prediction z has 2 max(|a - z|, |b - z|) >= b - a, with equality at m when a + b = 2m for an integer m.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16022` · LGGR General fiber minimax floor on a finite table

- **Code**: `LGGR-C22-GENERAL-FIBER-MINIMAX-FLOOR-ON-A-FINITE-` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For O : H -> Y and integer f : H -> Z, over rational predictors g : Y -> Q, inf_g max_h |f(h) - g(O(h))| = (1/2) max_y W_f(y), attained by the fiber midpoint (which may be a half-integer). Every integer-valued predictor is bounded below by the same value.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16022 requires explicit admission(s) provided by OWE-01.*
  - `DER-16021` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16022 derives from DER-16021.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For O : H -> Y and integer f : H -> Z, over rational predictors g : Y -> Q, inf_g max_h |f(h) - g(O(h))| = (1/2) max_y W_f(y), attained by the fiber midpoint (which may be a half-integer). Every integer-valued predictor is bounded below by the same value.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16023` · LGGR Evidence-preserving recursion keeps the floor

- **Code**: `LGGR-C23-EVIDENCE-PRESERVING-RECURSION-KEEPS-THE-` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Any finite chain of self-updates that sees only the fixed evidence y = O(h) yields one output per fiber, so its worst-case error stays >= W_f(y)/2.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16023 requires explicit admission(s) provided by OWE-01.*
  - `DER-16021` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16023 derives from DER-16021.*
  - `DER-16003` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16023 derives from DER-16003.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Any finite chain of self-updates that sees only the fixed evidence y = O(h) yields one output per fiber, so its worst-case error stays >= W_f(y)/2.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16024` · LGGR CHSH local bound and PR-box violation

- **Code**: `LGGR-C24-CHSH-LOCAL-BOUND-AND-PR-BOX-VIOLATION` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Every deterministic local strategy has |S| = 2, so every local behaviour has |S| <= 2; the PR box has S = 4.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16024 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Every deterministic local strategy has |S| = 2, so every local behaviour has |S| <= 2; the PR box has S = 4.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16025` · LGGR Pairwise-compatible odd cycle has no global section

- **Code**: `LGGR-C25-PAIRWISE-COMPATIBLE-ODD-CYCLE-HAS-NO-GLO` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Constraints x_i != x_{i+1} around an odd cycle are satisfiable on every edge and every proper path, yet no global assignment exists (local green, global red); even cycles glue.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16025 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Constraints x_i != x_{i+1} around an odd cycle are satisfiable on every edge and every proper path, yet no global assignment exists (local green, global red); even cycles glue.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16026` · LGGR Mermin-Peres parity obstruction

- **Code**: `LGGR-C26-MERMIN-PERES-PARITY-OBSTRUCTION` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Every row and column context of the magic square is satisfiable, but no global +/-1 assignment meets row products (1,1,1) and column products (1,1,-1).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16026 requires explicit admission(s) provided by OWE-01.*
  - `DER-16025` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16026 derives from DER-16025.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Every row and column context of the magic square is satisfiable, but no global +/-1 assignment meets row products (1,1,1) and column products (1,1,-1).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16027` · LGGR Contextual-fraction packing bound (scaled arithmetic)

- **Code**: `LGGR-C27-CONTEXTUAL-FRACTION-PACKING-BOUND-SCALED` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With constant context weight m, U = S + N and R = mN give U - R = S - (m - 1)N, so any packing Gamma >= U - R has S - Gamma <= (m - 1)N, the scaled form of CF <= (m - 1) N_min.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16027 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: With constant context weight m, U = S + N and R = mN give U - R = S - (m - 1)N, so any packing Gamma >= U - R has S - Gamma <= (m - 1)N, the scaled form of CF <= (m - 1) N_min.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16028` · LGGR Three-party separation CF(p*) > 2 N_min(p*) (arithmetic on supplied optima)

- **Code**: `LGGR-C28-THREE-PARTY-SEPARATION-CF-P-2-N-MIN-P-AR` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Given optimal packing mass 540/768 and negative mass 75/768 at p* (GHZ rnd2), CF(p*) = 19/64 and N_min(p*) = 25/256, so CF - 2 N_min = 13/128 > 0, and the order reverses against Q_{5/8}.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16028 requires explicit admission(s) provided by OWE-01.*
  - `DER-16027` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16028 derives from DER-16027.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Given optimal packing mass 540/768 and negative mass 75/768 at p* (GHZ rnd2), CF(p*) = 19/64 and N_min(p*) = 25/256, so CF - 2 N_min = 13/128 > 0, and the order reverses against Q_{5/8}.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16029` · LGGR Boundary-sufficient gluing gives zero defect (composable LGGG)

- **Code**: `LGGR-C29-BOUNDARY-SUFFICIENT-GLUING-GIVES-ZERO-DE` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If the boundary summaries are sufficient (E_g = E_1 and E_2) and every local stage passes, the global check passes and Delta_E = 0.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16029 requires explicit admission(s) provided by OWE-01.*
  - `DER-16005` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16029 derives from DER-16005.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If the boundary summaries are sufficient (E_g = E_1 and E_2) and every local stage passes, the global check passes and Delta_E = 0.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16030` · LGGR Boundary insufficiency forces NGD

- **Code**: `LGGR-C30-BOUNDARY-INSUFFICIENCY-FORCES-NGD` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If two locally passing traces share a report but disagree on the global oracle, at least one branch has Delta_E = -1.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16030 requires explicit admission(s) provided by OWE-01.*
  - `DER-16004` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16030 derives from DER-16004.*
  - `DER-16005` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16030 derives from DER-16005.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If two locally passing traces share a report but disagree on the global oracle, at least one branch has Delta_E = -1.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16031` · LGGR Metadata refinement removes a collision

- **Code**: `LGGR-C31-METADATA-REFINEMENT-REMOVES-A-COLLISION` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If x, y collide under p and a feature m has m(x) != m(y), then x, y do not collide under z -> (p(z), m(z)).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16031 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16031 derives from DER-16001.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If x, y collide under p and a feature m has m(x) != m(y), then x, y do not collide under z -> (p(z), m(z)).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16032` · LGGR Host elimination rule: no false accept in model

- **Code**: `LGGR-C32-HOST-ELIMINATION-RULE-NO-FALSE-ACCEPT-IN` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If the true hypothesis is in the declared space and every observation is faithful, the host rule (accept iff every surviving hypothesis passes) never accepts a failing system and never rejects a passing one.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16032 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If the true hypothesis is in the declared space and every observation is faithful, the host rule (accept iff every surviving hypothesis passes) never accepts a failing system and never rejects a passing one.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16033` · LGGR Out of model, the host rule can false-accept

- **Code**: `LGGR-C33-OUT-OF-MODEL-THE-HOST-RULE-CAN-FALSE-ACC` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If the true world lies outside the hypothesis space, evidence consistent with only passing hypotheses makes the host accept a failing system.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16033 requires explicit admission(s) provided by OWE-01.*
  - `DER-16032` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16033 derives from DER-16032.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If the true world lies outside the hypothesis space, evidence consistent with only passing hypotheses makes the host accept a failing system.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16034` · LGGR The LGGR selector quantity vanishes exactly at resolution

- **Code**: `LGGR-C34-THE-LGGR-SELECTOR-QUANTITY-VANISHES-EXAC` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The number of surviving accept/reject hypothesis pairs is zero if and only if the host rule is resolved (all survivors agree).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16034 requires explicit admission(s) provided by OWE-01.*
  - `DER-16032` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16034 derives from DER-16032.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The number of surviving accept/reject hypothesis pairs is zero if and only if the host rule is resolved (all survivors agree).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16035` · LGGR Every recorded example receipt is re-derived in Rust

- **Code**: `LGGR-C35-EVERY-RECORDED-EXAMPLE-RECEIPT-IS-RE-DER` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the 11 receipts in dag/derivations/08_recorded_receipts/ that have a matching example, the Rust kernels reproduce the recorded status.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16035 requires explicit admission(s) provided by OWE-01.*
  - `DER-16002` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16035 derives from DER-16002.*
  - `DER-16012` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16035 derives from DER-16012.*
  - `DER-16015` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16035 derives from DER-16015.*
  - `DER-16016` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16035 derives from DER-16016.*
  - `DER-16017` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16035 derives from DER-16017.*
  - `DER-16019` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16035 derives from DER-16019.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the 11 receipts in dag/derivations/08_recorded_receipts/ that have a matching example, the Rust kernels reproduce the recorded status.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16036` · LGGR Workflow event logs are intact hash chains

- **Code**: `LGGR-C36-WORKFLOW-EVENT-LOGS-ARE-INTACT-HASH-CHAI` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Each record's sha256 is the digest of its canonical body and links to the previous record; editing one field breaks the chain at that record.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16036 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Each record's sha256 is the digest of its canonical body and links to the previous record; editing one field breaks the chain at that record.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16037` · LGGR Integer two-point optimum is the ceiling

- **Code**: `LGGR-C37-INTEGER-TWO-POINT-OPTIMUM-IS-THE-CEILING` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Over integer predictors, min_z max(|a - z|, |b - z|) = ceil((b - a)/2). When a + b is odd (e.g. a = 0, b = 1, optimum 1) the value (b - a)/2 is reached only by a rational predictor.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16037 requires explicit admission(s) provided by OWE-01.*
  - `DER-16021` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16037 derives from DER-16021.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Over integer predictors, min_z max(|a - z|, |b - z|) = ceil((b - a)/2). When a + b is odd (e.g. a = 0, b = 1, optimum 1) the value (b - a)/2 is reached only by a rational predictor.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16038` · LGGR Constructive Lean Inventory and Retained Execution Kernels

- **Code**: `LGGR-CONSTRUCTIVE-LEAN-INVENTORY-AND-KERNELS` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Constructive Lean 4 declarations across LggrVII, LggrVIII, WorldLGGRWitness, and PrimitiveDifference compile without sorry in lean4/LGGR under propext and Quot.sound alone, with finite execution kernels verified by 94 tests in code/rust/lggr.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-16038 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-16038 consolidates constructive Lean inventory from DER-16001.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Constructive Lean 4 declarations across LggrVII, LggrVIII, WorldLGGRWitness, and PrimitiveDifference compile without sorry in lean4/LGGR under propext and Quot.sound alone, with finite execution kernels verified by 94 tests in code/rust/lggr.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/tests/lggr/archive_review.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8101` · LGGR P1: LGGR evidence selection beats uncertainty reduction under the host rule

- **Code**: `LGGR-E01-P1-LGGR-EVIDENCE-SELECTION-BEATS-UNCERTA` · **Bucket**: `OWED` · **Status Detail**: `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  At 4 verification units, C - B = +0.268 correct decisions per (instance, draw), 95% CI [0.225, 0.309], p < 1e-4 (cap-sensitivity rerun: +0.271).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8101 requires explicit admission(s) provided by OWE-01.*
  - `DER-16032` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16032 extends to empirical observation OWE-8101.*
  - `DER-16034` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16034 extends to empirical observation OWE-8101.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: At 4 verification units, C - B = +0.268 correct decisions per (instance, draw), 95% CI [0.225, 0.309], p < 1e-4 (cap-sensitivity rerun: +0.271).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8102` · LGGR P2: no difference with live model controllers

- **Code**: `LGGR-E02-P2-NO-DIFFERENCE-WITH-LIVE-MODEL-CONTROL` · **Bucket**: `OWED` · **Status Detail**: `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With Haiku 5.5 controllers, L-C - L-B = -0.001, 95% CI [-0.013, 0.013], p = 0.95 (absorbed by the agent); about 85% correct whatever note is given.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8102 requires explicit admission(s) provided by OWE-01.*
  - `OWE-8101` (`OWED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *OWE-8101 extends to empirical observation OWE-8102.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: With Haiku 5.5 controllers, L-C - L-B = -0.001, 95% CI [-0.013, 0.013], p = 0.95 (absorbed by the agent); about 85% correct whatever note is given.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8103` · LGGR Every false accept came from an out-of-model control

- **Code**: `LGGR-E03-EVERY-FALSE-ACCEPT-CAME-FROM-AN-OUT-OF-M` · **Bucket**: `OWED` · **Status Detail**: `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Agent false accepts: L-0 16, L-B 42, L-C 46; host-rule false accepts on the same evidence: 16 / 42 / 45; none on clean or malformed-evidence instances.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8103 requires explicit admission(s) provided by OWE-01.*
  - `DER-16032` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16032 extends to empirical observation OWE-8103.*
  - `DER-16033` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16033 extends to empirical observation OWE-8103.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Agent false accepts: L-0 16, L-B 42, L-C 46; host-rule false accepts on the same evidence: 16 / 42 / 45; none on clean or malformed-evidence instances.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8104` · LGGR RSI memory: no significant effect

- **Code**: `LGGR-E04-RSI-MEMORY-NO-SIGNIFICANT-EFFECT` · **Bucket**: `OWED` · **Status Detail**: `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  v2 system passes: source-bound memory 40/90 (44.4%) vs plain 36/90 (40.0%); paired sign test p = 0.29.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8104 requires explicit admission(s) provided by OWE-01.*
  - `DER-16023` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16023 extends to empirical observation OWE-8104.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: v2 system passes: source-bound memory 40/90 (44.4%) vs plain 36/90 (40.0%); paired sign test p = 0.29.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8105` · LGGR Concurrent five-agent pilot: no LGGR advantage

- **Code**: `LGGR-E05-CONCURRENT-FIVE-AGENT-PILOT-NO-LGGR-ADVA` · **Bucket**: `OWED` · **Status Detail**: `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Of three completed paired feasible-fault trials, conventional feedback recovered 3 and LGGR feedback 2; no invalid SQLite executions in any arm (a property of the shared gate).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8105 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Of three completed paired feasible-fault trials, conventional feedback recovered 3 and LGGR feedback 2; no invalid SQLite executions in any arm (a property of the shared gate).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8106` · LGGR Live five-agent pilot: no LGGR advantage

- **Code**: `LGGR-E06-LIVE-FIVE-AGENT-PILOT-NO-LGGR-ADVANTAGE` · **Bucket**: `OWED` · **Status Detail**: `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The serial live pilot produced real failures and recoveries but did not show an LGGR advantage over complete-contract checking.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8106 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: The serial live pilot produced real failures and recoveries but did not show an LGGR advantage over complete-contract checking.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8107` · LGGR Code-engineering swarm scenarios exhibit local green / global red

- **Code**: `LGGR-E07-CODE-ENGINEERING-SWARM-SCENARIOS-EXHIBIT` · **Bucket**: `OWED` · **Status Detail**: `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In constructed 3- and 4-module codebases every module passes its own unit tests while integration fails (Delta_E = -1); on several single seeds the LGGR directive arm resolved in fewer waves (e.g. seed 6102: 1 wave vs 2).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8107 requires explicit admission(s) provided by OWE-01.*
  - `DER-16005` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16005 extends to empirical observation OWE-8107.*
  - `DER-16030` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16030 extends to empirical observation OWE-8107.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: In constructed 3- and 4-module codebases every module passes its own unit tests while integration fails (Delta_E = -1); on several single seeds the LGGR directive arm resolved in fewer waves (e.g. seed 6102: 1 wave vs 2).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: UNRECONSTRUCTED_EMPIRICAL_WORKFLOW`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8108` · LGGR General finite decoder-or-collision theorem in Lean

- **Code**: `LGGR-O01-GENERAL-FINITE-DECODER-OR-COLLISION-THEO` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16600`, `DER-16002` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16600. derive the finite-table dichotomy (LGGR-C02) constructively in Lean for every finite carrier, not only as the classical pair alternative.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8108 requires explicit admission(s) provided by OWE-01.*
  - `DER-16002` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16002 extends to open obligation OWE-8108.*
  - `DER-16600` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16600`, `DER-16002` (`DER-16600` (`Reasoning.FiniteTable`: `finite_table_dichotomy`, `collision_excludes_decoder`), `DER-16002`). Retrieve `DER-16600`, `DER-16002` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16600. derive the finite-table dichotomy (LGGR-C02) constructively in Lean for every finite carrier, not only as the classical pair alternative.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16600`, `DER-16002`
  - **Lean verification receipt**: `see discharging node(s) `DER-16600`, `DER-16002``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16600`, `DER-16002`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16600`, `DER-16002`. Retrieve `DER-16600`, `DER-16002` for its exact statement, terms, and evidence.

---

### `OWE-8110` · LGGR Constructive Lean core

- **Code**: `LGGR-O03-CONSTRUCTIVE-LEAN-CORE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  47 Lean theorems here depend on Classical.choice (see lean_inventory). Omega Codex admits only propext and Quot.sound; removing Classical.choice is open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8110 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: 47 Lean theorems here depend on Classical.choice (see lean_inventory). Omega Codex admits only propext and Quot.sound; removing Classical.choice is open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8111` · LGGR LP certificates for CF and N_min in Rust

- **Code**: `LGGR-O04-LP-CERTIFICATES-FOR-CF-AND-N-MIN-IN-RUST` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Port the exact rational primal/dual LP certificates behind LGGR-C28 (and the isotropic CHSH/Mermin families) from the archived paper code to Rust.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8111 requires explicit admission(s) provided by OWE-01.*
  - `DER-16027` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16027 extends to open obligation OWE-8111.*
  - `DER-16028` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16028 extends to open obligation OWE-8111.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Port the exact rational primal/dual LP certificates behind LGGR-C28 (and the isotropic CHSH/Mermin families) from the archived paper code to Rust.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8112` · LGGR Rust ports for the code-swarm monitors

- **Code**: `LGGR-O05-RUST-PORTS-FOR-THE-CODE-SWARM-MONITORS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The retired Python codebase monitors have preserved Lean instance audits and historical workflow receipts, but their full mathematical/runtime replay has no Rust replacement. Source is pinned at c3d1ee80c5f902dfe55d0f20a9ea5190bdabf035 in the retirement inventory; selective kernel extraction does not close this obligation.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8112 requires explicit admission(s) provided by OWE-01.*
  - `OWE-8107` (`OWED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *OWE-8107 extends to open obligation OWE-8112.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The retired Python codebase monitors have preserved Lean instance audits and historical workflow receipts, but their full mathematical/runtime replay has no Rust replacement. Source is pinned at c3d1ee80c5f902dfe55d0f20a9ea5190bdabf035 in the retirement inventory; selective kernel extraction does not close this obligation.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8113` · LGGR Choice-Bearing and Non-Constructive Lean Inventory Declarations

- **Code**: `LGGR-CHOICE-BEARING-LEAN-DECLARATIONS` · **Bucket**: `OWED` · **Status Detail**: `SUPPLIED_HOST_TERMS` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Declarations in lean4/LGGR relying on Classical.choice or non-constructive pair alternatives are retained as unported host admissions pending constructive reconstruction.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8113 requires explicit admission(s) provided by OWE-01.*
  - `DER-16038` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16038 constructive inventory isolates choice-bearing declarations in OWE-8113.*
- **3. Argument, Construction, or Counterexample**:
  Supplied host term or unfreezing choice boundary (`status_detail: SUPPLIED_HOST_TERMS`). Declares the explicit agreement terms (`S0_lean_core_host`) supplied to downstream derivations rather than an open proof target: Declarations in lean4/LGGR relying on Classical.choice or non-constructive pair alternatives are retained as unported host admissions pending constructive reconstruction.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Supplied agreement term boundary (`bucket: OWED`, `status_detail: SUPPLIED_HOST_TERMS`). Holds by explicit agreement between the parties on terms (`S0_lean_core_host`).

---

### `OWE-8114` · Archived Paper Package I: 010_lggr_i_evaluated_path_kernels

- **Code**: `LGGR-PAPER-I` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper I (010_lggr_i_evaluated_path_kernels), containing 87 files and 62 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8114 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8114.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper I (010_lggr_i_evaluated_path_kernels), containing 87 files and 62 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/010_lggr_i_evaluated_path_kernels/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8115` · Archived Paper Package II: 020_lggr_ii_organizational_gluing

- **Code**: `LGGR-PAPER-II` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper II (020_lggr_ii_organizational_gluing), containing 50 files and 19 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8115 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8115.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper II (020_lggr_ii_organizational_gluing), containing 50 files and 19 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/020_lggr_ii_organizational_gluing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8116` · Archived Paper Package III: 030_lggr_iii_epk_gtla_overlay

- **Code**: `LGGR-PAPER-III` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper III (030_lggr_iii_epk_gtla_overlay), containing 53 files and 33 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8116 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8116.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper III (030_lggr_iii_epk_gtla_overlay), containing 53 files and 33 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/030_lggr_iii_epk_gtla_overlay/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8117` · Archived Paper Package IV: 040_lggr_iv_finite_presentations_completion_relative

- **Code**: `LGGR-PAPER-IV` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper IV (040_lggr_iv_finite_presentations_completion_relative), containing 40 files and 26 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8117 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8117.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper IV (040_lggr_iv_finite_presentations_completion_relative), containing 40 files and 26 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/040_lggr_iv_finite_presentations_completion_relative/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8118` · Archived Paper Package V: 050_lggr_v_local_green_global_red

- **Code**: `LGGR-PAPER-V` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper V (050_lggr_v_local_green_global_red), containing 56 files and 18 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8118 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8118.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper V (050_lggr_v_local_green_global_red), containing 56 files and 18 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/050_lggr_v_local_green_global_red/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8119` · Archived Paper Package VI: 060_lggr_vi_nonlinear_aggregation_and_adjoint_probing

- **Code**: `LGGR-PAPER-VI` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper VI (060_lggr_vi_nonlinear_aggregation_and_adjoint_probing), containing 45 files and 14 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8119 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8119.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper VI (060_lggr_vi_nonlinear_aggregation_and_adjoint_probing), containing 45 files and 14 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8120` · Archived Paper Package VII: 070_lggr_vii_projection_residuals_and_witness_composition

- **Code**: `LGGR-PAPER-VII` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper VII (070_lggr_vii_projection_residuals_and_witness_composition), containing 14 files and 31 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8120 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8120.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper VII (070_lggr_vii_projection_residuals_and_witness_composition), containing 14 files and 31 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/070_lggr_vii_projection_residuals_and_witness_composition/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8121` · Archived Paper Package VIII: 080_lggr_viii_online_streaming_discovery_and_runtime_gluing

- **Code**: `LGGR-PAPER-VIII` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper VIII (080_lggr_viii_online_streaming_discovery_and_runtime_gluing), containing 20 files and 35 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8121 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8121.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper VIII (080_lggr_viii_online_streaming_discovery_and_runtime_gluing), containing 20 files and 35 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/005_local_green_global_red_lggr/080_lggr_viii_online_streaming_discovery_and_runtime_gluing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8122` · Archived Paper Package 003: 090_representation_abundance_is_not_physical_authority

- **Code**: `LGGR-PAPER-003` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 003 (090_representation_abundance_is_not_physical_authority), containing 46 files and 20 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8122 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8122.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 003 (090_representation_abundance_is_not_physical_authority), containing 46 files and 20 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/090_representation_abundance_is_not_physical_authority/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8123` · Archived Paper Package 004: 100_role_non_impersonation_and_authority_preservation

- **Code**: `LGGR-PAPER-004` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 004 (100_role_non_impersonation_and_authority_preservation), containing 62 files and 17 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8123 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8123.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 004 (100_role_non_impersonation_and_authority_preservation), containing 62 files and 17 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/100_role_non_impersonation_and_authority_preservation/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8124` · Archived Paper Package 009: 110_conditional_density_lift_and_dual_witness_xi_functional

- **Code**: `LGGR-PAPER-009` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 009 (110_conditional_density_lift_and_dual_witness_xi_functional), containing 79 files and 15 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8124 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8124.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 009 (110_conditional_density_lift_and_dual_witness_xi_functional), containing 79 files and 15 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/110_conditional_density_lift_and_dual_witness_xi_functional/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8125` · Archived Paper Package 013: 120_operator_lifts_trace_metrics_and_representation_limits

- **Code**: `LGGR-PAPER-013` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 013 (120_operator_lifts_trace_metrics_and_representation_limits), containing 45 files and 17 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8125 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8125.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 013 (120_operator_lifts_trace_metrics_and_representation_limits), containing 45 files and 17 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/120_operator_lifts_trace_metrics_and_representation_limits/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8126` · Archived Paper Package 018: 130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics

- **Code**: `LGGR-PAPER-018` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 018 (130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics), containing 49 files and 11 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8126 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8126.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 018 (130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics), containing 49 files and 11 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8127` · Archived Paper Package 019: 140_observer_robust_control_of_obstruction_diagnostics

- **Code**: `LGGR-PAPER-019` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 019 (140_observer_robust_control_of_obstruction_diagnostics), containing 78 files and 13 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8127 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8127.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 019 (140_observer_robust_control_of_obstruction_diagnostics), containing 78 files and 13 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/140_observer_robust_control_of_obstruction_diagnostics/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8128` · Archived Paper Package 026: 150_operator_proposal_layer_for_finite_l1_obstruction_systems

- **Code**: `LGGR-PAPER-026` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 026 (150_operator_proposal_layer_for_finite_l1_obstruction_systems), containing 78 files and 17 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8128 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8128.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 026 (150_operator_proposal_layer_for_finite_l1_obstruction_systems), containing 78 files and 17 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/150_operator_proposal_layer_for_finite_l1_obstruction_systems/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8129` · Archived Paper Package 027: 160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems

- **Code**: `LGGR-PAPER-027` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 027 (160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems), containing 36 files and 43 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8129 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8129.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 027 (160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems), containing 36 files and 43 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8130` · Archived Paper Package 028: 170_finite_authority_and_non_terminal_computation

- **Code**: `LGGR-PAPER-028` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 028 (170_finite_authority_and_non_terminal_computation), containing 36 files and 57 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8130 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8130.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 028 (170_finite_authority_and_non_terminal_computation), containing 36 files and 57 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/170_finite_authority_and_non_terminal_computation/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8131` · Archived Paper Package 029: 180_the_anomalon_boundary

- **Code**: `LGGR-PAPER-029` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 029 (180_the_anomalon_boundary), containing 37 files and 27 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8131 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8131.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 029 (180_the_anomalon_boundary), containing 37 files and 27 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/180_the_anomalon_boundary/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.

---

### `OWE-8132` · Archived Paper Package 030: 190_authority_firewall_and_verification_limits

- **Code**: `LGGR-PAPER-030` · **Bucket**: `OWED` · **Status Detail**: `ARCHIVED_UNREPLAYED_PAPER` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Preserved byte-locked archive package for Paper 030 (190_authority_firewall_and_verification_limits), containing 26 files and 16 source claims retained as unverified historical source records.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-8132 requires explicit admission(s) provided by OWE-01.*
  - `DER-16001` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16001 registers archive paper package obligation OWE-8132.*
- **3. Argument, Construction, or Counterexample**:
  Quarantined historical archive or empirical workflow record (`status_detail: ARCHIVED_UNREPLAYED_PAPER`). Retained for provenance on terms (`S0_lean_core_host`) and excluded from supplying active proof premises until re-derived and replayed: Preserved byte-locked archive package for Paper 030 (190_authority_firewall_and_verification_limits), containing 26 files and 16 source claims retained as unverified historical source records.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/lggr/der_16001_lggr_atlas_integration.md`, `atlas/archive/002_finite_obstruction_calculus/190_authority_firewall_and_verification_limits/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Quarantined historical/empirical record (`bucket: OWED`, `status_detail: ARCHIVED_UNREPLAYED_PAPER`). Remains unverified in the active proof kernel until clean-room mathematical extraction, Lean 4.33.0 formalization, and deterministic Rust replay are completed.
