# Test Civilization · Witness Independence & Presentation Identity (`DER-10603`..`DER-10604`)

- **Folder Path**: `dag/derivations/test_civ/`
- **Place in the Derivation**: Rung 8–9 (Witness independence step counts and identity across presentations)
- **Canonical Reading Entry**: [`dag/derivations/test_civ/der_10603_witness_independence.md`](der_10603_witness_independence.md)
- **Primary DAG Claims**: 4 (`DERIVED`: 2, `OWED`: 2)
- **Total Referencing DAG Claims**: 4

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_10603_witness_independence.md` in `test_civ` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_10603_witness_independence.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `4` tracked files in `dag/derivations/test_civ/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 2 |
| `receipt` | 2 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 4 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 4 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **4** DAG claims (`DERIVED`: 2, `OWED`: 2; status breakdown: `LEAN4_AND_RUST_VERIFIED`: 2, `OPEN_PROOF_OBLIGATION`: 2). Each claim below answers the five canonical questions on its declared `holds_on` terms:

### `DER-10603` · Test civ slice 1: repeaters add no witnesses

- **Code**: `CIV-01-WITNESS-INDEPENDENCE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.TestCiv.WitnessIndependence, 36 theorems check the following for a civ whose actors are the elements of Fin size, so that every hearing link and every query names an actor of the civ; each actor may have observed a claim, may have heard it from listed actors, and may wear an authority mark. The origins of a belief are the observing actors reached by walking back along heard within a stated step budget, and the count is their number: the distinct declared observing actors reachable through the supplied hearing graph. A relay that did not observe and heard from one actor has that actor's origins one step later. An actor that neither observed nor heard has no origins. If nobody observed, every belief has zero origins however the actors cite each other, so a ring of n+1 citing voices has none. Reach does not read the authority mark, so changing the marks of a civ leaves its origins unchanged. With one observer and n repeaters each repeater has exactly 1 origin at budget 2, for every n. With k observers, one outlet that heard from all of them, and n repeaters of the outlet, each repeater has exactly k origins at budget 3 and the outlet k at budget 2, for every k and n; the instance k = 6, n = 1000 has 1007 actors and 6 origins. No function of the number of voices returns the count. That budget size always suffices is owed as OWE-8035. The count is provenance deduplication; it does not by itself make two signals independent. Axioms used are within propext and Quot.sound. The Rust twin code/rust/src/cognitive_warfare/src/witness_independence.rs is listed under rust_modules: its checked constructor refuses unequal tables and dangling hearing endpoints, and queries for unknown actors are refused. Its crate tests code/rust/src/cognitive_warfare/tests/witness_independence.rs (9 tests, including all 1,048,576 civs on 4 actors with self-links, where a cycle-safe graph search, the Lean mirror at budget 4 and transitive closure agree, and counterexamples showing that the size of a union of origin sets is not a two-signal criterion) passed on 2026-11-17 and are this node's Rust checks; the local gate cw_witness_independence runs them.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the test civ witness-independence slice.*
  - `DER-10601` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *Extends the institutions core from summaries of one record to a civ of actors who pass a claim along channels, and counts the independent witnesses behind each belief.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.TestCiv.WitnessIndependence` (`lean4/CognitiveWarfare/TestCiv/WitnessIndependence.lean`) and Rust implementation `code/rust/src/cognitive_warfare/src/witness_independence.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.TestCiv.WitnessIndependence, 36 theorems check the following for a civ whose actors are the elements of Fin size, so that every hearing link and every query names an actor of the civ; each actor may have observed a claim, may have heard it from listed actors, and may wear an authority mark. The origins of a belief are the observing actors reached by walking back along heard within a stated step budget, and the count is their number: the distinct declared observing actors reachable through the supplied hearing graph. A relay that did not observe and heard from one actor has that actor's origins one step later. An actor that neither observed nor heard has no origins. If nobody observed, every belief has zero origins however the actors cite each other, so a ring of n+1 citing voices has none. Reach does not read the authority mark, so changing the marks of a civ leaves its origins unchanged. With one observer and n repeaters each repeater has exactly 1 origin at budget 2, for every n. With k observers, one outlet that heard from all of them, and n repeaters of the outlet, each repeater has exactly k origins at budget 3 and the outlet k at budget 2, for every k and n; the instance k = 6, n = 1000 has 1007 actors and 6 origins. No function of the number of voices returns the count. That budget size always suffices is owed as OWE-8035. The count is provenance deduplication; it does not by itself make two signals independent. Axioms used are within propext and Quot.sound. The Rust twin code/rust/src/cognitive_warfare/src/witness_independence.rs is listed under rust_modules: its checked constructor refuses unequal tables and dangling hearing endpoints, and queries for unknown actors are refused. Its crate tests code/rust/src/cognitive_warfare/tests/witness_independence.rs (9 tests, including all 1,048,576 civs on 4 actors with self-links, where a cycle-safe graph search, the Lean mirror at budget 4 and transitive closure agree, and counterexamples showing that the size of a union of origin sets is not a two-signal criterion) passed on 2026-11-17 and are this node's Rust checks; the local gate cw_witness_independence runs them.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (36)**: `mem_upto`, `length_upto`, `any_congr_mem`, `filter_congr_mem`, `any_false`, `filter_false`, `any_upto_eq`, `filter_upto_zero`, `filter_upto_all`, `length_filter_upto_lt`, `map_map_own`, `allFin_val`, `any_map_own`, `length_filter_map_own`, `count_allFin`, `decide_fin_eq`, `relay_inherits`, `unsourced_has_no_origin`, `no_observer_no_origin`, `no_observer_count_zero`, `ring_voices_without_witness`, `authority_not_counted`, `authority_same_origins`, `star_source`, `star_repeater`, ... (36 total declarations)
  - **Lean verification receipt**: `dag/derivations/test_civ/evidence/lean_receipts/witness_independence_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/cognitive_warfare/tests/witness_independence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/test_civ/der_10603_witness_independence.md`, `atlas/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/CognitiveWarfare/TestCiv/WitnessIndependence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8035` · Test civ: a step budget of size always suffices

- **Code**: `CIV-01-FUEL-BOUND` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a civ of size n in CognitiveWarfare.TestCiv.WitnessIndependence, every observer that reach finds at some budget is found at budget n: every reachable origin has a path within n steps of this evaluator. DER-10603 states each count at the budget it uses (2 or 3); no Lean theorem checks this bound. The Rust crate test code/rust/src/cognitive_warfare/tests/witness_independence.rs checks it on all civs of 4 actors only, which leaves larger civs open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms stay required while this node is owed.*
  - `DER-10603` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *The witness counts are stated at fixed budgets; the general budget bound is owed.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`S0_lean_core_host`) required to discharge it: On a civ of size n in CognitiveWarfare.TestCiv.WitnessIndependence, every observer that reach finds at some budget is found at budget n: every reachable origin has a path within n steps of this evaluator. DER-10603 states each count at the budget it uses (2 or 3); no Lean theorem checks this bound. The Rust crate test code/rust/src/cognitive_warfare/tests/witness_independence.rs checks it on all civs of 4 actors only, which leaves larger civs open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/test_civ/der_10603_witness_independence.md`, `atlas/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10604` · Test civ slice 2: identity across presentations is a claim with listed terms

- **Code**: `CIV-02-IDENTITY-ACROSS-PRESENTATIONS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.TestCiv.IdentityAcrossPresentations (core Lean, no imports; axioms within propext and Quot.sound), two occurrences have closed participant carriers Fin a and Fin b and a candidate identification is a partial map Fin a -> Option (Fin b). Its listed terms are partial injection, an invariant key carried across, relations on a preservation list, and a changing feature with a stated update relation (requiring every feature to stay equal would forbid aging by stipulation). With an injective key at the later occurrence two key-preserving identifications with one domain are equal (key_injective_unique); a key-preserving map is a partial injection when the earlier key is injective (key_partial_injection). Fixtures by decide: at the reunion the identification keeps the key and the partner relation (reunion_terms_hold); one common tally of 2 refuses the astronaut's forty-year account (false_account_refused) while per-participant tallies 2 and 40 accept both continuations (honest_account_accepted); when two later participants share the astronaut's key, two different key-preserving identifications exist (mistaken_identity). The Rust twin code/rust/src/cognitive_warfare/src/identity_across_presentations.rs returns the first broken term as a typed refusal and lists key candidates; its crate tests code/rust/src/cognitive_warfare/tests/identity_across_presentations.rs (6 tests, including all 243 key tables on 2 and 3 participants with keys in 0..3, and tables that break the shared carriers, refused as ShapeMismatch before any indexing; the mapping has one entry per earlier participant, None for one left unmapped) are this node's Rust checks. Which keys and update relations a civ adopts, and how clock records and witnesses support an update, are owed as OWE-8036.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the test civ identity slice.*
  - `DER-10603` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that this node generalizes or extends to a broader carrier or stage) — *Extends the test civ from counting origins of a claim to identifying actors across occurrences.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.TestCiv.IdentityAcrossPresentations` (`lean4/CognitiveWarfare/TestCiv/IdentityAcrossPresentations.lean`) and Rust implementation `code/rust/src/cognitive_warfare/src/identity_across_presentations.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.TestCiv.IdentityAcrossPresentations (core Lean, no imports; axioms within propext and Quot.sound), two occurrences have closed participant carriers Fin a and Fin b and a candidate identification is a partial map Fin a -> Option (Fin b). Its listed terms are partial injection, an invariant key carried across, relations on a preservation list, and a changing feature with a stated update relation (requiring every feature to stay equal would forbid aging by stipulation). With an injective key at the later occurrence two key-preserving identifications with one domain are equal (key_injective_unique); a key-preserving map is a partial injection when the earlier key is injective (key_partial_injection). Fixtures by decide: at the reunion the identification keeps the key and the partner relation (reunion_terms_hold); one common tally of 2 refuses the astronaut's forty-year account (false_account_refused) while per-participant tallies 2 and 40 accept both continuations (honest_account_accepted); when two later participants share the astronaut's key, two different key-preserving identifications exist (mistaken_identity). The Rust twin code/rust/src/cognitive_warfare/src/identity_across_presentations.rs returns the first broken term as a typed refusal and lists key candidates; its crate tests code/rust/src/cognitive_warfare/tests/identity_across_presentations.rs (6 tests, including all 243 key tables on 2 and 3 participants with keys in 0..3, and tables that break the shared carriers, refused as ShapeMismatch before any indexing; the mapping has one entry per earlier participant, None for one left unmapped) are this node's Rust checks. Which keys and update relations a civ adopts, and how clock records and witnesses support an update, are owed as OWE-8036.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `key_injective_unique`, `key_partial_injection`, `reunion_terms_hold`, `false_account_refused`, `honest_account_accepted`, `mistaken_identity`
  - **Lean verification receipt**: `dag/derivations/test_civ/evidence/lean_receipts/identity_across_presentations_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/cognitive_warfare/tests/identity_across_presentations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/test_civ/der_10604_identity_across_presentations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/CognitiveWarfare/TestCiv/IdentityAcrossPresentations.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8036` · Which identity keys and update relations a civ adopts, and the evidence that supports an update

- **Code**: `CIV-02-IDENTITY-EVIDENCE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  DER-10604 checks a candidate identification against listed terms. Owed: a choice of keys and update relations for actors and institutions of the test civ, a rule for combining recognition, memories, clock records and accounts as evidence for an update (with DER-10603 origin counts so that repeated accounts do not count twice), and fixtures in which a mistaken identity and a false account are exposed by a further comparison.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the identity evidence remainder.*
  - `DER-10604` (`DERIVED`) via `motivates_bridge` (typed edge `motivates_bridge`) — *Identifications are checked against listed terms; choosing the terms and their evidence is owed.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`S0_lean_core_host`) required to discharge it: DER-10604 checks a candidate identification against listed terms. Owed: a choice of keys and update relations for actors and institutions of the test civ, a rule for combining recognition, memories, clock records and accounts as evidence for an update (with DER-10603 origin counts so that repeated accounts do not count twice), and fixtures in which a mistaken identity and a false account are exposed by a further comparison.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/test_civ/der_10604_identity_across_presentations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

