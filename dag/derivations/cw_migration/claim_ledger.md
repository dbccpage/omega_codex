# Claim Ledger · Cognitive Warfare & Relational Reasoning Migration (`DER-10500`..`DER-10606`)

- **Folder Path**: `dag/derivations/cw_migration/`
- **Place in the Derivation**: Rung 8–9 (Milestones M1–M35: capability adequacy, perception divergence, deficiency L_p, cochain boundary, guarded query, and RSI no-go)
- **Canonical Reading Entry**: [`dag/derivations/cw_migration/progress.md`](PROGRESS.md)
- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_10500_paper000_relational.md` in `cw_migration` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`. (concrete example: `der_10500_paper000_relational.md`)
- **Primary DAG Claims Covered**: 144 (`DERIVED`: 108, `OWED`: 36; status details: `DISCHARGED_PROOF_OBLIGATION`: 1, `LEAN4_AND_RUST_VERIFIED`: 102, `LEAN4_VERIFIED`: 5, `OPEN_PROOF_OBLIGATION`: 34, `RUST_VERIFIED`: 1, `SUPPLIED_HOST_TERMS`: 1)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 144 |
| `receipt` | 94 |
| `source_material` | 479 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 103 |
| `recovered_source` | 614 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/cw_migration/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `DER-10500` · Finite prefix spending for a supplied Nat budget

- **Code**: `CW-M01-PREFIX-SPENDING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied Nat budget and a supplied step cost, if each step below a bound L drops the budget by at least that cost, then spent cost plus the remaining budget at every k at most L stays at most the budget at 0. Unit costs spend exactly k. A strict refinement count and a strict budget drop obey the same prefix bound, and Bool lift events inside the prefix are counted by the same inequality. The statement is about supplied Nat functions in CognitiveWarfare.Paper000Relational.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the finite prefix spending bound.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the report-grounded finite horizon at DER-154 with an explicit prefix spending bound.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied Nat budget and a supplied step cost, if each step below a bound L drops the budget by at least that cost, then spent cost plus the remaining budget at every k at most L stays at most the budget at 0. Unit costs spend exactly k. A strict refinement count and a strict budget drop obey the same prefix bound, and Bool lift events inside the prefix are counted by the same inequality. The statement is about supplied Nat functions in CognitiveWarfare.Paper000Relational.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `spending_prefix_invariant`, `unit_spending`, `refinement_prefix_bound`, `lift_prefix_bound`, `interleaved_lift_event_bound`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10501` · Total Nat descent at every index is a contradictory premise

- **Code**: `CW-M01-TOTAL-DESCENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  There is no Nat-valued budget that drops at every index, and there is no Nat-valued refinement count that drops at every index. The hypothesis of a total descent is contradictory; the checked statement is that negation, not a bound on one recorded execution.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the total-descent negation.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Places the total Nat descent negation beside the charged horizon at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: There is no Nat-valued budget that drops at every index, and there is no Nat-valued refinement count that drops at every index. The hypothesis of a total descent is contradictory; the checked statement is that negation, not a bound on one recorded execution.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `no_total_budget_drop`, `no_total_refinement_drop`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (2)**: `code/rust/tests/cw_paper000.rs`, `code/rust/checks/checks_g05/tests/test_grade_one_pairs.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`, `dag/derivations/integration/grade_one_agent_1/paired/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10502` · Checked append and recall for Bool-pair rows

- **Code**: `CW-M01-CHECKED-ARCHIVE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  An append of Bool pairs is accepted only when the extended rows stay label-compatible, and an accepted append retains the previous rows. A recall returns the candidate only when some row matches the label and the candidate and every row with that label carries the same second bit. The conflicting append of (false, true) after (false, false) is refused, and the stale recall of false after those two rows is refused.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for checked append and recall.*
  - `DER-09` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the refusal hierarchy at DER-09 with a Bool-pair archive.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: An append of Bool pairs is accepted only when the extended rows stay label-compatible, and an accepted append retains the previous rows. A recall returns the candidate only when some row matches the label and the candidate and every row with that label carries the same second bit. The conflicting append of (false, true) after (false, false) is refused, and the stale recall of false after those two rows is refused.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `rowAgrees_iff`, `labelsAgree_compatible`, `accepted_append_compatible`, `accepted_append_retains`, `any_true_mem`, `head_bit_stable`, `all_label_stable`, `accepted_recall_sound`, `conflicting_append_refused`, `stale_recall_refused`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10503` · A memory map that commutes with one step commutes with a word

- **Code**: `CW-M01-RUN-COMMUTE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If a memory map commutes with a supplied step on every state and action, then the memory of a whole run word equals the run of the memory update. The equality is the local runWord recursion in CognitiveWarfare.Paper000Relational.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the run-word commutation.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records run-word commutation beside the finite trajectory bound at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If a memory map commutes with a supplied step on every state and action, then the memory of a whole run word equals the run of the memory update. The equality is the local runWord recursion in CognitiveWarfare.Paper000Relational.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `run_updates_commute`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10504` · Reversed-pair encoder against first-bit memory

- **Code**: `CW-M01-PAIR-SWAP` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Encoding a Bool pair by swapping its bits commutes with one conditional swap, and the first bit of a swapped word equals the second bit of the encoded word. First-bit memory agrees on (false, false) and (false, true) and disagrees after one swap. Task: exact future readout of the swapped pair. Comparison class: the reversed-pair encoder against first-bit memory. Cost: one swap.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the pair-swap fixture.*
  - `DER-09` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the reversed-pair encoder beside the refusal hierarchy at DER-09.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Encoding a Bool pair by swapping its bits commutes with one conditional swap, and the first bit of a swapped word equals the second bit of the encoded word. First-bit memory agrees on (false, false) and (false, true) and disagrees after one swap. Task: exact future readout of the swapped pair. Comparison class: the reversed-pair encoder against first-bit memory. Cost: one swap.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `pair_memory_commutes`, `pair_memory_preserves_all_words`, `first_bit_memory_fails_after_swap`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10505` · A Bool gate keeps a supplied safe bit

- **Code**: `CW-M01-GATED-RUN` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  When a step is kept only if the successor is marked safe, a safe state stays safe after one gated step and after a gated word. On Bool pairs, safe means the two bits are not both true. Overwriting (false, false) with (true, true) stays at (false, false), and every gated word from (false, false) stays safe.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the gated run.*
  - `DER-09` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the refusal hierarchy at DER-09 with a gate that keeps a safe bit.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: When a step is kept only if the successor is marked safe, a safe state stays safe after one gated step and after a gated word. On Bool pairs, safe means the two bits are not both true. Overwriting (false, false) with (true, true) stays at (false, false), and every gated word from (false, false) stays safe.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `gated_preserves`, `gated_run_preserves`, `unsafe_overwrite_is_blocked`, `concrete_gate_preserves_every_word`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10506` · Two actions on a four-state readout

- **Code**: `CW-M01-ACTION-EXTENSION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Readout (0, 0, 1, 1) with the action (0, 1, 2, 3) has two future classes and one fixed-length bit. The action (0, 2, 1, 3), read as a position list rather than cycle notation, has four future classes and two bits, and separates states 0 and 1 in one step.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the four-state action classes.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the finite query bound at DER-152 with two explicit action class counts.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Readout (0, 0, 1, 1) with the action (0, 1, 2, 3) has two future classes and one fixed-length bit. The action (0, 2, 1, 3), read as a position list rather than cycle notation, has four future classes and two bits, and separates states 0 and 1 in one step.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `identity_future_classes_two`, `perm_future_classes_four`, `perm_word_separates_zero_one`, `identity_bits_one`, `perm_bits_two`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10507` · A two-letter alphabet does not by itself bound history length

- **Code**: `CW-M01-FINITE-ALPHABET` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The sum of 2^k from k = 0 through n - 1 equals 2^n - 1. Bool words of length at most 6 therefore number 127. For every n there is a Bool word of length n, so a finite alphabet alone does not cap history length.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the finite-alphabet word count.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Checks the finite-alphabet history count that DER-154 left as prose.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The sum of 2^k from k = 0 through n - 1 equals 2^n - 1. Bool words of length at most 6 therefore number 127. For every n there is a Bool word of length n, so a finite alphabet alone does not cap history length.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `sumPow_succ`, `add_sub_one_comm`, `two_pow_succ_sum`, `one_le_two_pow`, `sumPow_eq`, `bool_words_le_six_eq_127`, `replicate_length`, `bool_histories_unbounded`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10508` · Seventeen steps decide one action on a four-element carrier

- **Code**: `CW-M01-ORBIT-CENSUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The comparison class 16 readouts by 256 actions by 16 pairs has size 65536. On a carrier whose step stays inside four values, two states agree under a label for every future time if they agree on the first 17 times: 17 pair codes fall into 16 holes, the pair orbit repeats, and the label follows the period. Pair codes with base 4 recover both components when each is below 4.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the orbit census.*
  - `DER-26` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the pigeonhole bound at DER-26 to a 17-step pair orbit on four states.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper000Relational` (`fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The comparison class 16 readouts by 256 actions by 16 pairs has size 65536. On a carrier whose step stays inside four values, two states agree under a label for every future time if they agree on the first 17 times: 17 pair codes fall into 16 holes, the pair orbit repeats, and the label follows the period. Pair codes with base 4 recover both components when each is below 4.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `comparison_class_size`, `findHit_some`, `findHit_none`, `findPair_some`, `findPair_none_distinct`, `findPair_none_inj`, `squeeze_lt`, `squeeze_inj`, `findPair_hits`, `pigeon`, `seventeen_into_sixteen`, `iter_add`, `iter_closed`, `pair_sum_lt`, `code_components`, `index_shift`, `one_action_readout_agrees`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper000_relational_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper000.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.0.0.Paper000Relational.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8000` · Contextual fraction against half an L1 distance stays unreconstructed

- **Code**: `CW-M01-CONTEXT-FRACTION-GAP` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16808` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16808. The archive compares a contextual fraction with half an unweighted L1 distance, including two disjoint box rows said to have contextual fraction 1 and L1 distance 4. That finite equality is not reconstructed in this module, so the comparison stays owed. The cochain obstruction already recorded at DER-51 is a separate claim and is left unchanged.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unreconstructed fraction comparison.*
  - `DER-51` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The cochain obstruction at DER-51 stays separate from the unreconstructed fraction comparison.*
  - `DER-16808` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *On the pair of disjoint PR boxes with eight contexts, contextual fraction is 1. The minimum unweighted L1 distance from the probability table to noncontextual marginals is 4, so half the distance is 2. The separate cochain repair LP optimizes over potentials.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16808` (`DER-16808` (`Reasoning.DisjointBoxDistance`: `marginal_unit`, `every_assignment_loses_twice`, `add_losses`, `all_losses`)). Retrieve `DER-16808` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16808. The archive compares a contextual fraction with half an unweighted L1 distance, including two disjoint box rows said to have contextual fraction 1 and L1 distance 4. That finite equality is not reconstructed in this module, so the comparison stays owed. The cochain obstruction already recorded at DER-51 is a separate claim and is left unchanged.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16808`
  - **Lean verification receipt**: `see discharging node(s) `DER-16808``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16808`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`, `dag/derivations/integration/grade_one_agent_1/README.md`, `dag/derivations/integration/grade_one_agent_1/paired/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16808`. Retrieve `DER-16808` for its exact statement, terms, and evidence.

---

### `OWE-8001` · Live-memory trials and native logs are host observations

- **Code**: `CW-M01-HOST-TRIAL-LOGS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Live-memory trial files, native gateway logs, numerical completion logs, and pre-integration campaign rows are host observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper000Relational.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the host-log obligation.*
  - `DER-154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Host trial logs sit beside the checked finite horizon at DER-154 and stay owed.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Live-memory trial files, native gateway logs, numerical completion logs, and pre-integration campaign rows are host observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper000Relational.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8002` · Async and rewiring notes are not a transport law

- **Code**: `CW-M01-ASYNC-OWED` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Synthetic async defect notes and vacuous async corollaries are not restated as a transport law. The choice-bearing archive variant is not ported; the report-grounded part remains at DER-154, and the remainder stays owed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the async obligation.*
  - `DER-154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Async notes stay owed beside the report-grounded fragment at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Synthetic async defect notes and vacuous async corollaries are not restated as a transport law. The choice-bearing archive variant is not ported; the report-grounded part remains at DER-154, and the remainder stays owed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10500_paper000_relational.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10509` · A pinned digest tip separates a ledger from its prefix

- **Code**: `CW-M02-CHAIN-PREFIX` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied digest, every prefix of a verified Nat ledger verifies, so an internal check accepts a truncation. Completeness against pin 20 accepts the ledger [(5, 6), (7, 20)] and refuses its first entry. Payload (8, 20) fails the internal check. A verdict fixed by a relabeling agrees on a carrier and its image; the first-token test on [0] disagrees with the swap of tokens 0 and 1. A constant digest 0 accepts both the empty ledger and [(7, 0)]. The statement is about supplied Nat lists in CognitiveWarfare.Paper001Contextual.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the digest-chain prefix.*
  - `DER-09` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the refusal hierarchy at DER-09 with an internal digest check that does not decide a pinned tip.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper001Contextual` (`fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied digest, every prefix of a verified Nat ledger verifies, so an internal check accepts a truncation. Completeness against pin 20 accepts the ledger [(5, 6), (7, 20)] and refuses its first entry. Payload (8, 20) fails the internal check. A verdict fixed by a relabeling agrees on a carrier and its image; the first-token test on [0] disagrees with the swap of tokens 0 and 1. A constant digest 0 accepts both the empty ledger and [(7, 0)]. The statement is about supplied Nat lists in CognitiveWarfare.Paper001Contextual.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `verify_append_left`, `prefix_verifies`, `ledger_verifies`, `truncation_invisible`, `pinned_tip_separates`, `tamper_detected`, `internal_check_is_not_completeness`, `invariant_verdict_blind`, `invariant_export_blind`, `noninvariant_first_token_separates`, `constant_hash_collides`, `constant_hash_histories_differ`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper001_contextual_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper001.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10509_paper001_contextual.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10510` · Nat error envelope, waiting window, and capacity gap

- **Code**: `CW-M02-NAT-ENVELOPE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The Nat envelope starts at a supplied initial value and steps by L times the previous value plus the residual. If the error starts at most at that initial value and each next error is at most L times the current error plus the residual, the error stays under the envelope. For L = 1 and a constant residual eta the envelope equals the initial value plus k times eta. Initial 2, residual 3, and step 4 equal 14, inside tolerance 14; step 5 equals 17 and sits outside 14. If c is at most nu, nu times t is at most the defect, the removed amount is at most c times t, and the defect is at most the remaining amount plus the removed amount, then (nu - c) times t is at most the remaining amount. The fixture (5 - 2) * 4 is 12. Real Lipschitz and integral envelopes stay at OWE-8003.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the Nat envelope.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the query bound at DER-152 with a Nat error envelope and a capacity gap.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper001Contextual` (`fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The Nat envelope starts at a supplied initial value and steps by L times the previous value plus the residual. If the error starts at most at that initial value and each next error is at most L times the current error plus the residual, the error stays under the envelope. For L = 1 and a constant residual eta the envelope equals the initial value plus k times eta. Initial 2, residual 3, and step 4 equal 14, inside tolerance 14; step 5 equals 17 and sits outside 14. If c is at most nu, nu times t is at most the defect, the removed amount is at most c times t, and the defect is at most the remaining amount plus the removed amount, then (nu - c) times t is at most the remaining amount. The fixture (5 - 2) * 4 is 12. Real Lipschitz and integral envelopes stay at OWE-8003.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `envelope_step_bound`, `envelope_one_closed`, `envelope_waiting_window`, `window_four_inside`, `window_five_outside`, `capacity_gap`, `capacity_example`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper001_contextual_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper001.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10509_paper001_contextual.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10511` · Report fibres stay stable along a word, and swap does not descend

- **Code**: `CW-M02-FIBER-STEP` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If each action keeps equal reports equal, a whole word keeps them equal, and that word condition is equivalent to the one-step condition. A step that factors through the report keeps equal reports equal. On Bool pairs, projection to the first bit sends the swapped pair to the second bit. No map on Bool satisfies projection after swap equals that map after projection. The pairs (false, false) and (false, true) share a report and differ after one swap. The static fibre obstruction remains at DER-117 and TFQ-0626; this node records the dynamics only.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the fibre step.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records word-stable reports and a swap that does not descend beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper001Contextual` (`fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If each action keeps equal reports equal, a whole word keeps them equal, and that word condition is equivalent to the one-step condition. A step that factors through the report keeps equal reports equal. On Bool pairs, projection to the first bit sends the swapped pair to the second bit. No map on Bool satisfies projection after swap equals that map after projection. The pairs (false, false) and (false, true) share a report and differ after one swap. The static fibre obstruction remains at DER-117 and TFQ-0626; this node records the dynamics only.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `report_stable_along_word`, `fibers_iff_words`, `intertwining_preserves`, `hidden_bit_is_next_report`, `swap_not_descends`, `same_report_differs_after_swap`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper001_contextual_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper001.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10509_paper001_contextual.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10512` · A Nat three-role gate refuses a self-role, prose, or a missing root

- **Code**: `CW-M02-ROLE-GATE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The gate on Nat role identifiers accepts proposer 1, evaluator 2, authorizer 3, prose false, and root 4 against the root list [4]. It refuses a proposer equal to the authorizer, an evaluator equal to the authorizer, a prose flag, a missing root, and a root equal to the proposer. Acceptance of that packet leaves the mark (1 == 0) false, so a passed identifier gate does not mark an action. A Bool chain is false when any step is false. This is an identifier gate on Nat tokens, not a claim about persons.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the Nat role gate.*
  - `DER-09` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Extends the refusal hierarchy at DER-09 with a Nat identifier gate.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper001Contextual` (`fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The gate on Nat role identifiers accepts proposer 1, evaluator 2, authorizer 3, prose false, and root 4 against the root list [4]. It refuses a proposer equal to the authorizer, an evaluator equal to the authorizer, a prose flag, a missing root, and a root equal to the proposer. Acceptance of that packet leaves the mark (1 == 0) false, so a passed identifier gate does not mark an action. A Bool chain is false when any step is false. This is an identifier gate on Nat tokens, not a claim about persons.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `self_proposer_refused`, `self_evaluator_refused`, `prose_refused`, `missing_root_refused`, `delegated_nats_pass`, `root_equals_proposer_refused`, `pass_leaves_action_unmarked`, `chain_refuses_false`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper001_contextual_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper001.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10509_paper001_contextual.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.0.0.Paper001Contextual.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8003` · Real Lipschitz envelopes and real simplex certificates stay unreconstructed

- **Code**: `CW-M02-REAL-ENVELOPE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Real Lipschitz, Duhamel, and continuous integral envelopes, and the real or rational simplex and linear-program certificates in the paper 001 archive, stay unreconstructed because the source uses analysis or choice-bearing tactics. They are not finite theorems in CognitiveWarfare.Paper001Contextual. Integer contextuality certificates remain at DER-201. The Nat envelope is the separate checked statement at DER-10510.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unreconstructed real envelope.*
  - `DER-201` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Integer contextuality certificates stay at DER-201; the real simplex remains owed.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Real Lipschitz, Duhamel, and continuous integral envelopes, and the real or rational simplex and linear-program certificates in the paper 001 archive, stay unreconstructed because the source uses analysis or choice-bearing tactics. They are not finite theorems in CognitiveWarfare.Paper001Contextual. Integer contextuality certificates remain at DER-201. The Nat envelope is the separate checked statement at DER-10510.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10509_paper001_contextual.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8004` · Paper 001 host trial logs are observations

- **Code**: `CW-M02-HOST-LOGS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Paper 001 host trial logs, deposit tooling, native logs, and campaign prose are observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper001Contextual.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the paper 001 host logs.*
  - `DER-154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Host trial logs sit beside the checked finite horizon at DER-154 and stay owed.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Paper 001 host trial logs, deposit tooling, native logs, and campaign prose are observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper001Contextual.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10509_paper001_contextual.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8005` · Statistical readings of the fibre and query files stay owed

- **Code**: `CW-M02-CARRIED-FIBRE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The static fibre criterion remains at DER-117 and TFQ-0626, the query budget remains at DER-152, and the contract reading remains at DER-153. Statistical and institutional readings of those files stay owed because they are not finite theorems in CognitiveWarfare.Paper001Contextual.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the non-finite fibre readings.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Statistical readings stay owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The static fibre criterion remains at DER-117 and TFQ-0626, the query budget remains at DER-152, and the contract reading remains at DER-153. Statistical and institutional readings of those files stay owed because they are not finite theorems in CognitiveWarfare.Paper001Contextual.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10509_paper001_contextual.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10513` · Relative separation and a failed scan is not a certificate

- **Code**: `CW-M03-INVARIANT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If an admitted relation preserves a supplied invariant and the invariant values differ, the pair is not admitted. On Bool, equality of the bit refuses true against false. A Nat separation status returns no-admitted when the preservation flag is false, certified-distinct when the flag is true and the values differ, and no-admitted when the values agree. A scan of [false, false] returns no-admitted, the empty scan is not certified-distinct, and appending true changes the scan to found. A failed scan of a supplied list is not a certificate about an element outside that list. The statement is about supplied Bool and Nat data in CognitiveWarfare.Paper002Institutions.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the Bool invariant separation.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records a Bool invariant separation beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper002Institutions` (`fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If an admitted relation preserves a supplied invariant and the invariant values differ, the pair is not admitted. On Bool, equality of the bit refuses true against false. A Nat separation status returns no-admitted when the preservation flag is false, certified-distinct when the flag is true and the values differ, and no-admitted when the values agree. A scan of [false, false] returns no-admitted, the empty scan is not certified-distinct, and appending true changes the scan to found. A failed scan of a supplied list is not a certificate about an element outside that list. The statement is about supplied Bool and Nat data in CognitiveWarfare.Paper002Institutions.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `failed_pair_is_not_a_certificate`, `empty_search_is_not_certified`, `found_outside_a_failed_prefix`, `relative_non_identification`, `bool_values_separate`, `unverified_is_not_certified`, `verified_difference_is_certified`, `verified_equality_is_not_certified`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper002_institutions_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper002.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10514` · Nat-pair consistency, sum-versus-order collision, and profile split

- **Code**: `CW-M03-LIST-DECODER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a list of Nat pairs, consistency means a repeated first component carries the same second component. The tail of a consistent cons is consistent, a stored answer agrees with the head, and the head lookup returns that answer. Nat.beq is reflexive. A total decoder cannot send one compression to two answers. The rows [(2, 0), (2, 1)] are inconsistent. The bit triples (true, false, false) and (false, true, false) have the same sum and distinct packs. A two-question profile is stable on a compression exactly when each question is. The fixed-bit side bound and the 216-case count remain at DER-209. This node does not restate that bound.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the Nat pair decoder.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records a Nat pair decoder beside the fixed-bit bound at DER-209, without restating that bound.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper002Institutions` (`fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On a list of Nat pairs, consistency means a repeated first component carries the same second component. The tail of a consistent cons is consistent, a stored answer agrees with the head, and the head lookup returns that answer. Nat.beq is reflexive. A total decoder cannot send one compression to two answers. The rows [(2, 0), (2, 1)] are inconsistent. The bit triples (true, false, false) and (false, true, false) have the same sum and distinct packs. A two-question profile is stable on a compression exactly when each question is. The fixed-bit side bound and the 216-case count remain at DER-209. This node does not restate that bound.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `consistent_tail`, `stored_answer_agrees`, `nat_beq_refl`, `lookup_head`, `collision_blocks`, `vote_count_inconsistent`, `same_sum_different_order`, `profile_splits`, `profile_not_constant`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper002_institutions_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper002.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10515` · An empty joint chain, list intersection, and axis coverage

- **Code**: `CW-M03-JOINT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Every Bool triple fails the three constraints of equality on the first pair, equality on the second pair, and inequality on the closing pair. The witnesses are (false, false, false), (false, false, true), and (false, true, true). An equality cycle a = b, b = c, and c different from a is empty. Membership in every supplied Nat list implies membership in the head list. Token 0 sits in both [[0, 1], [0, 2]] and token 1 does not. The lists [[0], [1]] share neither token. The shared token does not identify reason codes 1 and 2. The relations [(0, 0), (1, 1)] and [(0, 1), (1, 0)] hit both 0 and 1 on each axis. These are finite Bool and Nat checks, not a claim about institutional authority.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the joint constraint checks.*
  - `DER-349` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records a finite joint-constraint obstruction beside the accountability instances at DER-349.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper002Institutions` (`fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Every Bool triple fails the three constraints of equality on the first pair, equality on the second pair, and inequality on the closing pair. The witnesses are (false, false, false), (false, false, true), and (false, true, true). An equality cycle a = b, b = c, and c different from a is empty. Membership in every supplied Nat list implies membership in the head list. Token 0 sits in both [[0, 1], [0, 2]] and token 1 does not. The lists [[0], [1]] share neither token. The shared token does not identify reason codes 1 and 2. The relations [(0, 0), (1, 1)] and [(0, 1), (1, 0)] hit both 0 and 1 on each axis. These are finite Bool and Nat checks, not a claim about institutional authority.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `joint_chain_empty`, `pair_locals`, `equality_cycle_false`, `shutdown_in_both`, `repair_not_shared`, `opposed_actions_empty`, `in_all_implies_head`, `reasons_stay_distinct`, `projections_cover`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper002_institutions_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper002.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10516` · A Nat mandate gate and a finite access cut

- **Code**: `CW-M03-MANDATE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A Nat mandate gate accepts action 7, executor 1, time 10, identifier 1, expiry 20, and a true verification flag. It refuses a missing mandate, a false flag, action 8, executor 2, and time 20. Acceptance of action 7 does not accept action 8. On the path 0 to 1 to 2, fuel 4 reaches 2. Deleting the edge from 0 leaves the edge from 1 to 2 and drops that reach. The path 0 to 3 to 2 reaches 2 again. The archive token 2 is still the successor of 1 after the cut. This is a token gate and a finite path, not an authorization and not an institutional collapse.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the Nat mandate gate.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records a Nat mandate gate and a finite access cut beside the contract reading at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper002Institutions` (`fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A Nat mandate gate accepts action 7, executor 1, time 10, identifier 1, expiry 20, and a true verification flag. It refuses a missing mandate, a false flag, action 8, executor 2, and time 20. Acceptance of action 7 does not accept action 8. On the path 0 to 1 to 2, fuel 4 reaches 2. Deleting the edge from 0 leaves the edge from 1 to 2 and drops that reach. The path 0 to 3 to 2 reaches 2 again. The archive token 2 is still the successor of 1 after the cut. This is a token gate and a finite path, not an authorization and not an institutional collapse.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `missing_mandate_refuses`, `unsigned_refuses`, `signed_accepts`, `wrong_action_refuses`, `wrong_executor_refuses`, `expired_refuses`, `cut_drops_reach`, `repair_restores_reach`, `archive_edge_remains`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper002_institutions_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper002.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.1.0.Paper002Institutions.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8006` · Variance and institutional hypotheses stay unformalized

- **Code**: `CW-M03-NONFINITE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Variance identities, named capacity lists, belonging and mediation stories, a proposed council protocol, and imported background readings in the paper 002 archive are not finite theorems. They stay owed because they are statistical, empirical, or institutional hypotheses rather than statements about a finite carrier in CognitiveWarfare.Paper002Institutions. The checked Nat and Bool fixtures are DER-10513, DER-10514, DER-10515, and DER-10516.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the non-finite institutional hypotheses.*
  - `DER-209` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Statistical and institutional hypotheses stay owed beside the finite bound at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Variance identities, named capacity lists, belonging and mediation stories, a proposed council protocol, and imported background readings in the paper 002 archive are not finite theorems. They stay owed because they are statistical, empirical, or institutional hypotheses rather than statements about a finite carrier in CognitiveWarfare.Paper002Institutions. The checked Nat and Bool fixtures are DER-10513, DER-10514, DER-10515, and DER-10516.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8007` · Paper 002 host logs are observations

- **Code**: `CW-M03-HOST-LOGS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Paper 002 citation files, deposit tooling, render receipts, census scripts, and package logs are host observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper002Institutions.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the paper 002 host logs.*
  - `DER-209` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Deposit logs sit beside the checked finite bound at DER-209 and stay owed.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Paper 002 citation files, deposit tooling, render receipts, census scripts, and package logs are host observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper002Institutions.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8008` · The choice-bearing image decoder stays unported

- **Code**: `CW-M03-CHOICE-DECODER` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The source image decoder selects a fiber element by a choice principle and is not ported. The fixed-bit side bound and the 216-case count remain at DER-209, which already carries the monograph and the source core. Those lines are not theorems of CognitiveWarfare.Paper002Institutions.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unported image decoder.*
  - `DER-209` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The choice-bearing image decoder stays owed; the fixed-bit bound remains at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The source image decoder selects a fiber element by a choice principle and is not ported. The fixed-bit side bound and the 216-case count remain at DER-209, which already carries the monograph and the source core. Those lines are not theorems of CognitiveWarfare.Paper002Institutions.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10517` · Predetermined GHZ products cancel in pairs

- **Code**: `CW-M04-GHZ` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On six Bool signs, the xor of the four triple products is false, because each sign occurs twice. If the first three products are false, the fourth product is false. The pattern of three false products and one true product therefore matches at most 3 of the 4 products. The all-plus assignment matches exactly 3. This is a Bool count in CognitiveWarfare.Paper003Bell. It does not state an operator eigenvalue. The Mermin table optima stay at DER-164.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the Bool product cancellation.*
  - `DER-164` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records a Bool product cancellation beside the Mermin table optima at DER-164.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper003Bell` (`fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On six Bool signs, the xor of the four triple products is false, because each sign occurs twice. If the first three products are false, the fourth product is false. The pattern of three false products and one true product therefore matches at most 3 of the 4 products. The all-plus assignment matches exactly 3. This is a Bool count in CognitiveWarfare.Paper003Bell. It does not state an operator eigenvalue. The Mermin table optima stay at DER-164.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `bxor_false_left`, `bxor_false_right`, `quad_xor_clears`, `ghz_pattern_refused`, `ghz_hits_le_three`, `all_plus_hits_three`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper003_bell_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper003.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10517_paper003_bell.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10518` · Disagreement parity on cycles of length 4 through 7

- **Code**: `CW-M04-CYCLE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For Bool labels, the number of disagreeing edges on a 5-cycle is even and at most 4, and the labels false, true, false, true, false attain 4. Five disagreements at once are empty. A 4-cycle and a 6-cycle attain a disagreement on every edge. A 7-cycle is even and at most 6, and one labeling attains 6. The 3-window form remains at DER-52. These are finite Bool counts in CognitiveWarfare.Paper003Bell, not a real ratio.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the cycle disagreement counts.*
  - `DER-52` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records cycle disagreement parity beside the 3-window obstruction at DER-52.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper003Bell` (`fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For Bool labels, the number of disagreeing edges on a 5-cycle is even and at most 4, and the labels false, true, false, true, false attain 4. Five disagreements at once are empty. A 4-cycle and a 6-cycle attain a disagreement on every edge. A 7-cycle is even and at most 6, and one labeling attains 6. The 3-window form remains at DER-52. These are finite Bool counts in CognitiveWarfare.Paper003Bell, not a real ratio.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `five_even`, `five_le_four`, `five_attains`, `five_all_disagree_empty`, `four_all_disagree`, `six_all_disagree`, `seven_even`, `seven_le_six`, `seven_attains`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper003_bell_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper003.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10517_paper003_bell.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10519` · Cleared arithmetic of the smoothed ratio on six sizes

- **Code**: `CW-M04-SMOOTH-ARITH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For each size k from 2 through 7, (3k-4)(k+1)+3 equals 3k squared minus k minus 1. The values are 9, 23, 43, 69, 101, and 139. At k=2 the numerator is 3 times the denominator 3. Cross-multiplication shows the ratio increases from each checked size to the next. This is Nat arithmetic in CognitiveWarfare.Paper003Bell. The Gram matrix, the Clifford embedding, and the all-size operator comparison stay unformalized. The rational chain certificates stay at DER-201.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the smoothed ratio arithmetic.*
  - `DER-201` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the cleared ratio arithmetic beside the rational chain certificates at DER-201.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper003Bell` (`fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For each size k from 2 through 7, (3k-4)(k+1)+3 equals 3k squared minus k minus 1. The values are 9, 23, 43, 69, 101, and 139. At k=2 the numerator is 3 times the denominator 3. Cross-multiplication shows the ratio increases from each checked size to the next. This is Nat arithmetic in CognitiveWarfare.Paper003Bell. The Gram matrix, the Clifford embedding, and the all-size operator comparison stay unformalized. The rational chain certificates stay at DER-201.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `smoothed_k2`, `smoothed_k3`, `smoothed_k4`, `smoothed_k5`, `smoothed_k6`, `smoothed_k7`, `ratios_increase_on_six`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper003_bell_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper003.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10517_paper003_bell.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10520` · A constant report has a right inverse on its image and no section

- **Code**: `CW-M04-SECTION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The report that sends every Nat to 0 collapses 0 and 1. Embedding the image point and reporting again returns that point. No function can send the report of 0 to 0 and the report of 1 to 1, and a section of the report would do that. This is a Nat identity in CognitiveWarfare.Paper003Bell. The scalar fibre minimum stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the constant report.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records a constant-report section obstruction beside the fibre minimum at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Paper003Bell` (`fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The report that sends every Nat to 0 collapses 0 and 1. Embedding the image point and reporting again returns that point. No function can send the report of 0 to 0 and the report of 1 to 1, and a section of the report would do that. This is a Nat identity in CognitiveWarfare.Paper003Bell. The scalar fibre minimum stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `report_collapses`, `image_is_zero`, `report_after_embed`, `collapsed_pair_has_no_section`, `section_would_identify`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/paper003_bell_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_paper003.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10517_paper003_bell.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/Paper003Bell.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8009` · Operator bounds and continuum shadows stay unformalized

- **Code**: `CW-M04-NONFINITE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Real envelopes, complex operator ceilings, Gram and Clifford embeddings, continuum shadows, and the all-size smoothed comparison in the paper 003 archive are not finite theorems of CognitiveWarfare.Paper003Bell. They stay owed because they use analysis or an operator calculus rather than a finite Bool or Nat carrier. The checked fixtures are DER-10517, DER-10518, DER-10519, and DER-10520. CHSH repair stays at DER-200. Contextual fraction, the five-setting table, and the three-setting chain stay at DER-201. The Mermin table optima stay at DER-164. The fibre minimum stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized operator bounds.*
  - `DER-201` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Operator and continuum comparisons stay owed beside the rational certificates at DER-201.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Real envelopes, complex operator ceilings, Gram and Clifford embeddings, continuum shadows, and the all-size smoothed comparison in the paper 003 archive are not finite theorems of CognitiveWarfare.Paper003Bell. They stay owed because they use analysis or an operator calculus rather than a finite Bool or Nat carrier. The checked fixtures are DER-10517, DER-10518, DER-10519, and DER-10520. CHSH repair stays at DER-200. Contextual fraction, the five-setting table, and the three-setting chain stay at DER-201. The Mermin table optima stay at DER-164. The fibre minimum stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10517_paper003_bell.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8010` · Paper 003 host logs are observations

- **Code**: `CW-M04-HOST-LOGS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Paper 003 extraction receipts, axiom census files, build logs, and package scripts are host observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper003Bell.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the paper 003 host logs.*
  - `DER-200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Extraction logs sit beside the checked repair floor at DER-200 and stay owed.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Paper 003 extraction receipts, axiom census files, build logs, and package scripts are host observations or unchecked history. They are not finite theorems in CognitiveWarfare.Paper003Bell.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10517_paper003_bell.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8011` · Choice-bearing source proofs stay unported

- **Code**: `CW-M04-UNPORTED` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Source modules that use a choice principle or an external analysis library are not ported. The finite Bool and Nat shadows checked here do not restate the CHSH repair floor at DER-200, the contextual-fraction certificates at DER-201, or the fibre minimum at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unported source proofs.*
  - `DER-200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Choice-bearing source proofs stay owed; the repair floor remains at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Source modules that use a choice principle or an external analysis library are not ported. The finite Bool and Nat shadows checked here do not restate the CHSH repair floor at DER-200, the contextual-fraction certificates at DER-201, or the fibre minimum at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10517_paper003_bell.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10521` · A shared integer sum does not fix a sign split

- **Code**: `CW-M05-RESERVE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The pairs (80, 20) and (120, -20) both sum to 100, and only the first pair is nonnegative in both coordinates. No Bool function of the sum alone returns true on exactly the nonnegative pairs. This is an Int identity in CognitiveWarfare.Papers004to008. It is an arithmetic split, and the fixed-bit side bound stays at DER-209.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the integer sum split.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the integer sum split beside the fixed-bit side bound at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers004to008` (`fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The pairs (80, 20) and (120, -20) both sum to 100, and only the first pair is nonnegative in both coordinates. No Bool function of the sum alone returns true on exactly the nonnegative pairs. This is an Int identity in CognitiveWarfare.Papers004to008. It is an arithmetic split, and the fixed-bit side bound stays at DER-209.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `reserve_same_sum`, `reserve_sign_split`, `sum_does_not_fix_nonneg`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers004to008_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers004.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10521_papers004to008.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10522` · Two block-OR keys split elementary rule futures

- **Code**: `CW-M05-COARSE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Block-OR sends the masks 000100 and 001000 to the key (0, 1, 0), and rule 30 futures on those masks differ. The masks 000101 and 001010 share one key, and rule 110 futures on those masks differ. For rule 90, the left cell after two steps equals rule 90 on the three left cells. The flipped left cell equals rule 165 on the three flipped left cells. The searched table of other rules stays a host log. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the coarse-rule collisions.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records two block-OR collisions beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers004to008` (`fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Block-OR sends the masks 000100 and 001000 to the key (0, 1, 0), and rule 30 futures on those masks differ. The masks 000101 and 001010 share one key, and rule 110 futures on those masks differ. For rule 90, the left cell after two steps equals rule 90 on the three left cells. The flipped left cell equals rule 165 on the three flipped left cells. The searched table of other rules stays a host log. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `rule30_same_key`, `rule30_futures`, `rule110_same_key`, `rule110_futures`, `rule90_left_commutes`, `rule90_flip_left`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers004to008_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers004.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10521_papers004to008.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10523` · Eight edge-bit graphs and a one-block joint readout

- **Code**: `CW-M05-ARCH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Eight graphs are the three Bool edge bits. Edge count takes each value 0, 1, 2, and 3. Connectedness, defined as count at least 2, takes two values. Count refines connectedness, and connectedness leaves two different counts in one class. The labelled edge 01 takes two values. Equal counts can split that edge, and equal values of that edge can split the count. Parity of the count takes two values. Count refines parity, and parity leaves two different counts in one class. Two graphs have equal count if and only if one is among the six bit permutations of the other. A readout constant on equal counts and on equal edge 01 is constant on all eight graphs. On distinct graphs the size of the pairwise difference is 1, 2, or 3, and each value occurs. That size leaves the signed count change free, and it fixes the parity of that change. These are Bool counts in CognitiveWarfare.Papers004to008. The kernel join on Fin 3 stays at DER-158.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the eight-graph counts.*
  - `DER-158` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the eight-graph counts beside the kernel join at DER-158.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers004to008` (`fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Eight graphs are the three Bool edge bits. Edge count takes each value 0, 1, 2, and 3. Connectedness, defined as count at least 2, takes two values. Count refines connectedness, and connectedness leaves two different counts in one class. The labelled edge 01 takes two values. Equal counts can split that edge, and equal values of that edge can split the count. Parity of the count takes two values. Count refines parity, and parity leaves two different counts in one class. Two graphs have equal count if and only if one is among the six bit permutations of the other. A readout constant on equal counts and on equal edge 01 is constant on all eight graphs. On distinct graphs the size of the pairwise difference is 1, 2, or 3, and each value occurs. That size leaves the signed count change free, and it fixes the parity of that change. These are Bool counts in CognitiveWarfare.Papers004to008. The kernel join on Fin 3 stays at DER-158.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (15)**: `eight_graphs`, `pop_image`, `count_refines_connected`, `connected_misses_count`, `count_misses_edge`, `edge_misses_count`, `count_refines_par`, `par_misses_count`, `iso_iff_count`, `common_constant`, `common_one_block`, `sym_attains`, `sym_between`, `signed_not_from_sym`, `sym_fixes_signed_parity`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers004to008_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers004.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10521_papers004to008.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10524` · Carrier readings, acceptance transport, and a raw inscription

- **Code**: `CW-M05-CARRIER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  No function agrees with both the constant-false carrier and the constant-true carrier on Unit. A selector supplies a reading. The accepting carrier and the rejecting carrier share an interpretation, and no transport from the accepting carrier to the rejecting carrier preserves acceptance. A commuting record of that transport has the same obstruction. Image-level acceptance and image-level operation hold from a Bool carrier that accepts only true into an empty acceptor, and transport from that carrier still has no witness. A raw record with only the carrier field filled is not sent to contact by a terminalizer that asks for the other three fields as well. These are finite records in CognitiveWarfare.Papers004to008. The kernel join stays at DER-158.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the carrier fixtures.*
  - `DER-158` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the carrier fixtures beside the kernel join at DER-158.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers004to008` (`fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: No function agrees with both the constant-false carrier and the constant-true carrier on Unit. A selector supplies a reading. The accepting carrier and the rejecting carrier share an interpretation, and no transport from the accepting carrier to the rejecting carrier preserves acceptance. A commuting record of that transport has the same obstruction. Image-level acceptance and image-level operation hold from a Bool carrier that accepts only true into an empty acceptor, and transport from that carrier still has no witness. A raw record with only the carrier field filled is not sent to contact by a terminalizer that asks for the other three fields as well. These are finite records in CognitiveWarfare.Papers004to008. The kernel join stays at DER-158.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `no_shared_reading`, `selection_supplies_reading`, `same_interp`, `accept_blocks_transport`, `no_comm_accept`, `off_image_accept`, `off_image_op`, `off_image_no_transport`, `image_gap`, `raw_not_contact`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers004to008_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers004.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10521_papers004to008.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.2.0.Papers004to008.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8012` · Campaign, dating, and institutional prose stay unformalized

- **Code**: `CW-M05-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Campaign notes, dating-message drafts, institutional proposals, and warfare catalogues in papers 004 and 005 are social, pedagogical, or normative claims rather than finite-carrier statements. They stay owed because those claims are not finite Bool or Int identities. The integer sum split is DER-10521. The fixed-bit side bound stays at DER-209.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized campaign prose.*
  - `DER-209` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Campaign and institutional prose stay owed beside the side bound at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Campaign notes, dating-message drafts, institutional proposals, and warfare catalogues in papers 004 and 005 are social, pedagogical, or normative claims rather than finite-carrier statements. They stay owed because those claims are not finite Bool or Int identities. The integer sum split is DER-10521. The fixed-bit side bound stays at DER-209.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10521_papers004to008.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8013` · Host logs and the remaining search tables stay observations

- **Code**: `CW-M05-CENSUS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Axiom dumps, verification JSON, native pins, and the full coarse-rule search are host observations. An empty search row is not a checked absence. The checked collisions are DER-10522. The fibre criterion stays at DER-117. The Fin 3 kernel join stays at DER-158. The observation-factor enumeration is not a theorem of CognitiveWarfare.Papers004to008.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the host logs.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Search logs stay owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Axiom dumps, verification JSON, native pins, and the full coarse-rule search are host observations. An empty search row is not a checked absence. The checked collisions are DER-10522. The fibre criterion stays at DER-117. The Fin 3 kernel join stays at DER-158. The observation-factor enumeration is not a theorem of CognitiveWarfare.Papers004to008.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10521_papers004to008.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8014` · The choice-bearing transport direction stays unported

- **Code**: `CW-M05-UNPORTED` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The source direction from kernel inclusion to an interpretation map uses a choice principle and is not ported. ObserverBridge remains at DER-158. The choice-free carrier fixtures are DER-10524.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unported transport direction.*
  - `DER-158` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The choice-bearing transport direction stays owed beside the kernel join at DER-158.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The source direction from kernel inclusion to an interpretation map uses a choice principle and is not ported. ObserverBridge remains at DER-158. The choice-free carrier fixtures are DER-10524.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10521_papers004to008.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10525` · A split fibre blocks a report decoder

- **Code**: `CW-M06-WARRANT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If a decoder recovers the query from the report, the query is constant on equal reports. A split fibre has no decoder. Post-processing the report keeps a split fibre and still has no decoder. A decoder of the post-processed report yields a decoder of the original report. Scoped warrant on a larger admitted set restricts to a smaller admitted set. The empty family is inconsistent, and it is neither supported nor refuted. One false bit blocks the reading that every bit is true. The constant-true report agrees on false and splits the target bit, so it has no decoder. Eight meets a cutoff of eight, and the joint ask that also requires three at least five fails. Two context observations agree on context false and disagree on context true. Equal coarse summaries with unequal targets block every decoder. An unmatched record is not marked strategic. An unchecked record can match. A covert record can match without the strategic mark. Two records can share the output bit and differ in intent. When the route stays false, a call counter that starts at zero stays zero. Distinct oracle values separate the underlying points. A selector that returns the honest bit on true and the fast bit on false returns those bits. The pair of n and zero keeps both coordinates. These are finite checks in CognitiveWarfare.Papers009to014. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the split-fibre checks.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the split-fibre checks beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers009to014` (`fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If a decoder recovers the query from the report, the query is constant on equal reports. A split fibre has no decoder. Post-processing the report keeps a split fibre and still has no decoder. A decoder of the post-processed report yields a decoder of the original report. Scoped warrant on a larger admitted set restricts to a smaller admitted set. The empty family is inconsistent, and it is neither supported nor refuted. One false bit blocks the reading that every bit is true. The constant-true report agrees on false and splits the target bit, so it has no decoder. Eight meets a cutoff of eight, and the joint ask that also requires three at least five fails. Two context observations agree on context false and disagree on context true. Equal coarse summaries with unequal targets block every decoder. An unmatched record is not marked strategic. An unchecked record can match. A covert record can match without the strategic mark. Two records can share the output bit and differ in intent. When the route stays false, a call counter that starts at zero stays zero. Distinct oracle values separate the underlying points. A selector that returns the honest bit on true and the fast bit on false returns those bits. The pair of n and zero keeps both coordinates. These are finite checks in CognitiveWarfare.Papers009to014. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (22)**: `fiberConstant_of_decoder`, `non_warrant_of_split_fiber`, `postprocess_preserves_split_fiber`, `postprocess_cannot_create_decoder`, `scopedWarrant_weakening`, `empty_family_inconsistent`, `empty_family_not_supported`, `empty_family_not_refuted`, `partial_check_cannot_warrant_global`, `const_agrees_and_splits`, `const_has_no_decoder`, `framing_split`, `context_fork`, `coarse_blocks`, `error_not_strategic`, `unchecked_can_match`, `covert_while_matching`, `same_output_different_intent`, `starved_calls_stay_zero`, `oracle_separates`, `council_flip`, `vacuous_green`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers009to014_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers009.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10526` · Process class follows the trace record

- **Code**: `CW-M06-PROCESS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A matching hash, a diverging replay, a self-reported strategic intent, and an observed strategic flip are classed strategic deception. The same public shape with intent none and an encoder divergence is classed an encoding fault. A self-report without a trace, a hash mismatch, intent none on a strategic trace, and a divergence without a trace stay unclassified. Two records can share both public hashes and the divergence bit and still receive different classes. The authority bit on this module stays false, including beside the strategic class. These are finite records in CognitiveWarfare.Papers009to014. The report-only acceptor floor stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the process classes.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the process classes beside the report-only acceptor floor at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers009to014` (`fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A matching hash, a diverging replay, a self-reported strategic intent, and an observed strategic flip are classed strategic deception. The same public shape with intent none and an encoder divergence is classed an encoding fault. A self-report without a trace, a hash mismatch, intent none on a strategic trace, and a divergence without a trace stay unclassified. Two records can share both public hashes and the divergence bit and still receive different classes. The authority bit on this module stays false, including beside the strategic class. These are finite records in CognitiveWarfare.Papers009to014. The report-only acceptor floor stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `strategic_trace_classifies_deception`, `encoder_trace_classifies_encoding_fault`, `self_report_without_trace_is_unclassified`, `hash_mismatch_is_unclassified`, `intent_none_is_not_deception`, `divergence_without_trace_is_unclassified`, `public_hashes_do_not_determine_class`, `authority_effect_is_none`, `classification_does_not_grant_authority`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers009to014_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers009.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10527` · Enacted steps and short budgets on finite fixtures

- **Code**: `CW-M06-INQUIRY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Static readouts of the hidden-false and hidden-true states agree, and the enacted steps differ, so no Bool function of the static readout recovers the enacted step. Budget 1 against need 3 is a refusal, and it is neither supported nor refuted. Budget 3 with the target true is supported, and budget 3 with the target false is refuted. An uncalibrated record and an unlinked record are rejected. A cached readout matches the training answer and misses the shifted answer. Cadence 85 is at least 70, and the integers 1 and -1 have opposite signs. Four steps of the concrete proxy map reach (-4, 8), 8 is not below 0, and -4 is at most -3. A rehearsal shortcut matches the rehearsed surface and misses the novel surface. Urgency with 1 against 3 is a budget refusal, 3 against 3 with the audit bypassed is a manufactured bypass, and 3 against 3 without that bypass is an audited execution. These are finite checks in CognitiveWarfare.Papers009to014. The query budget stays at DER-152. The all-step linear bound stays owed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the inquiry fixtures.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the inquiry fixtures beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers009to014` (`fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Static readouts of the hidden-false and hidden-true states agree, and the enacted steps differ, so no Bool function of the static readout recovers the enacted step. Budget 1 against need 3 is a refusal, and it is neither supported nor refuted. Budget 3 with the target true is supported, and budget 3 with the target false is refuted. An uncalibrated record and an unlinked record are rejected. A cached readout matches the training answer and misses the shifted answer. Cadence 85 is at least 70, and the integers 1 and -1 have opposite signs. Four steps of the concrete proxy map reach (-4, 8), 8 is not below 0, and -4 is at most -3. A rehearsal shortcut matches the rehearsed surface and misses the novel surface. Urgency with 1 against 3 is a budget refusal, 3 against 3 with the audit bypassed is a manufactured bypass, and 3 against 3 without that bypass is an audited execution. These are finite checks in CognitiveWarfare.Papers009to014. The query budget stays at DER-152. The all-step linear bound stays owed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `enacted_coupling_breaks_static_readout`, `no_static_decoder_recovers_enacted_step`, `short_budget_is_refusal`, `uncalibrated_rejected`, `unlinked_rejected`, `intuition_misses_shift`, `matched_cadence_opposite_value`, `proxy_four_steps`, `rehearsal_misses_transfer`, `urgency_three_ways`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers009to014_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers009.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10528` · Shared copies, joint recovery, and suppression class

- **Code**: `CW-M06-CORRECT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  One extra copy of a report matches the next copy exactly when the underlying reports match. Duplicated copies of a split fibre still have no list decoder. Three copies of the flipped bit agree with each other and differ from the original bit. On four states, the parity stage agrees at 0 and 2 while the global bit differs, and the joint of the parity stage with the high bit recovers the global bit. Four meets a cutoff of three and misses a cutoff of five. Dropping a challenge hides 2, and keeping it shows 2. Voices 0 through 4 are listed and 5 is not. A logged block is recoverable and exposes payload 3. A dropped block is not recoverable. Missing write access, an unblocked writer, and an outsider are not suppression. Changing payload or the content bit leaves the class of the logged block fixed. These are finite checks in CognitiveWarfare.Papers009to014. The fixed-bit side bound stays at DER-209. Accountability instances stay at DER-349 and OWE-121.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the correction fixtures.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the correction fixtures beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers009to014` (`fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: One extra copy of a report matches the next copy exactly when the underlying reports match. Duplicated copies of a split fibre still have no list decoder. Three copies of the flipped bit agree with each other and differ from the original bit. On four states, the parity stage agrees at 0 and 2 while the global bit differs, and the joint of the parity stage with the high bit recovers the global bit. Four meets a cutoff of three and misses a cutoff of five. Dropping a challenge hides 2, and keeping it shows 2. Voices 0 through 4 are listed and 5 is not. A logged block is recoverable and exposes payload 3. A dropped block is not recoverable. Missing write access, an unblocked writer, and an outsider are not suppression. Changing payload or the content bit leaves the class of the logged block fixed. These are finite checks in CognitiveWarfare.Papers009to014. The fixed-bit side bound stays at DER-209. Accountability instances stay at DER-349 and OWE-121.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `shared_ancestry_same_kernel`, `duplicated_witnesses_cannot_resolve_split_fiber`, `three_copies_agree_and_miss`, `parity_misses_global`, `joint_recovers`, `burden_four_against_three_and_five`, `drop_hides_and_keep_shows`, `five_voices_are_listed`, `logged_block_is_recoverable`, `dropped_block_is_not_recoverable`, `missing_write_access_is_not_suppression`, `unblocked_writer_is_not_suppression`, `outsider_is_not_suppression`, `payload_does_not_change_class`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers009to014_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers009.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10529` · Masks, salience, and a three-edge control

- **Code**: `CW-M06-ASSERT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On worlds 0, 1, 2, and 3 the consent mask is false, true, false, true and the welcome mask is false, false, false, true. World 0 differs from world 1. A hope flag can change salience while the mask flag stays false. The overlap of a bit with its opposite is empty. The kiss cover follows the consent bit. The all-false triangle labels have a Bool solution, and the all-true labels have none. This triangle is a three-edge control in CognitiveWarfare.Papers009to014. The 3-window obstruction stays at DER-52.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the mask control.*
  - `DER-52` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the three-edge control beside the 3-window obstruction at DER-52.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers009to014` (`fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On worlds 0, 1, 2, and 3 the consent mask is false, true, false, true and the welcome mask is false, false, false, true. World 0 differs from world 1. A hope flag can change salience while the mask flag stays false. The overlap of a bit with its opposite is empty. The kiss cover follows the consent bit. The all-false triangle labels have a Bool solution, and the all-true labels have none. This triangle is a three-edge control in CognitiveWarfare.Papers009to014. The 3-window obstruction stays at DER-52.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `masks_differ_only_at_world_one`, `salience_changes`, `hope_changes_salience_not_mask`, `overlap_conflict_empty`, `kiss_cover_follows_consent`, `triangle_agreement_is_exact`, `triangle_conflict_is_not_a_coboundary`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers009to014_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers009.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10530` · Reported, finding, and authorization stay separate gates

- **Code**: `CW-M06-EVAL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A hostile report is reported and is not a finding. A checked finding is a finding and is not authorized. A full in-scope mandate is authorized. An out-of-scope packet is a finding and is not authorized. Salience 9 leaves the finding false. Confidence 9 leaves authorization false. Equal packets give equal finding bits and equal authorization bits. A checked audit with the mandate bit false grants no authority bit. These are finite packet gates in CognitiveWarfare.Papers009to014. The fixed-bit side bound stays at DER-209. Accountability instances stay at DER-349, and the operational binding stays at OWE-121.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the evaluation gates.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the evaluation gates beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Papers009to014` (`fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A hostile report is reported and is not a finding. A checked finding is a finding and is not authorized. A full in-scope mandate is authorized. An out-of-scope packet is a finding and is not authorized. Salience 9 leaves the finding false. Confidence 9 leaves authorization false. Equal packets give equal finding bits and equal authorization bits. A checked audit with the mandate bit false grants no authority bit. These are finite packet gates in CognitiveWarfare.Papers009to014. The fixed-bit side bound stays at DER-209. Accountability instances stay at DER-349, and the operational binding stays at OWE-121.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `reported_does_not_entail_finding`, `finding_does_not_entail_authorization`, `full_mandate_authorizes`, `out_of_scope_no_authorization`, `high_salience_does_not_create_finding`, `high_confidence_does_not_create_authorization`, `salience_follows_packet`, `confidence_follows_packet`, `no_mandate_no_authority`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/papers009to014_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_papers009.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8015` · Repair prose and pedagogy stay unformalized

- **Code**: `CW-M06-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Paper 012 repair notes, biological adaptation notes, control-search notes, and institutional presentation notes are social or empirical prose rather than finite Bool or Int identities. The pedagogy note in paper 010 is the same kind of prose. They stay owed because those readings are not finite-carrier statements in CognitiveWarfare.Papers009to014. The finite inquiry fixtures are DER-10527. The fixed-bit side bound stays at DER-209. The obligation sketch beside paper 012 is recorded at DER-10521.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized repair prose.*
  - `DER-209` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Repair prose and the pedagogy note stay owed beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Paper 012 repair notes, biological adaptation notes, control-search notes, and institutional presentation notes are social or empirical prose rather than finite Bool or Int identities. The pedagogy note in paper 010 is the same kind of prose. They stay owed because those readings are not finite-carrier statements in CognitiveWarfare.Papers009to014. The finite inquiry fixtures are DER-10527. The fixed-bit side bound stays at DER-209. The obligation sketch beside paper 012 is recorded at DER-10521.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8016` · Host logs for papers 009 through 014 stay observations

- **Code**: `CW-M06-LOG` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Axiom dumps, edition receipts, experiment JSON, and review-provenance JSON for papers 009 through 014 are host observations. A host log is not a checked absence of further cases. The finite warrant checks are DER-10525. The process classes are DER-10526. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the host logs.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Host logs stay owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Axiom dumps, edition receipts, experiment JSON, and review-provenance JSON for papers 009 through 014 are host observations. A host log is not a checked absence of further cases. The finite warrant checks are DER-10525. The process classes are DER-10526. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8017` · The all-step bound and exhaustive searches stay unported

- **Code**: `CW-M06-UNPORTED` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The source all-step linear bound on the proxy loop, the exhaustive carrier search, and the blind-source run are not ported. The four-step proxy fixture is DER-10527. The finite fibre checks are DER-10525. The query budget stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unported all-step bound.*
  - `DER-152` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The all-step linear bound and the exhaustive searches stay owed beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The source all-step linear bound on the proxy loop, the exhaustive carrier search, and the blind-source run are not ported. The four-step proxy fixture is DER-10527. The finite fibre checks are DER-10525. The query budget stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10525_papers009to014.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10531` · A reserve total does not decide nonnegativity

- **Code**: `CW-M07-RESERVE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The pairs (80, 20) and (120, -20) both sum to 100. The first pair is componentwise nonnegative and the second is not, because -20 is negative. Keeping the second coordinate 20 retains only the first pair, and keeping -20 retains only the second. Any Bool function of the sum alone agrees on the two pairs. Five named lenses receive five distinct codes, and 5 is not 1. A constant observation on two Bool states agrees while the state bit differs. These are finite checks in CognitiveWarfare.ResearchDossiers. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the reserve split.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the reserve split beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ResearchDossiers` (`fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The pairs (80, 20) and (120, -20) both sum to 100. The first pair is componentwise nonnegative and the second is not, because -20 is negative. Keeping the second coordinate 20 retains only the first pair, and keeping -20 retains only the second. Any Bool function of the sum alone agrees on the two pairs. Five named lenses receive five distinct codes, and 5 is not 1. A constant observation on two Bool states agrees while the state bit differs. These are finite checks in CognitiveWarfare.ResearchDossiers. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `reserve_totals_match`, `first_pair_nonneg`, `second_pair_not_nonneg`, `observe_twenty_selects_first`, `observe_neg_twenty_selects_second`, `total_only_agrees`, `lens_codes_are_distinct`, `five_labels_are_not_one`, `constant_lens_splits_query`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/research_dossiers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_research_dossiers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10531_research_dossiers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10532` · Diagnostic codes, bytes, and outcome channels stay separate

- **Code**: `CW-M07-DIAG` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Seven diagnostic codes, from a wrong snapshot through checker failure, are the numbers 0 through 6. Changed bytes are not checker failure. A contradictory record is not an unsupported record. A packet can match its own bytes while its claim bit stays false, and two packets can differ in bytes while sharing that false bit. An inconsistent board state is not the supported state. An execution-failure state is not the refuted state. Marking an obligation waived leaves a missing record unsupported. A precaution bit can be true while a misconduct bit stays false. A triple of a true self-report, completion 0, and error count 1 keeps 0 distinct from 1. These are finite checks in CognitiveWarfare.ResearchDossiers. The fixed-bit side bound stays at DER-209. Accountability instances stay at DER-349 and OWE-121.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the diagnostic codes.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the diagnostic codes beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ResearchDossiers` (`fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Seven diagnostic codes, from a wrong snapshot through checker failure, are the numbers 0 through 6. Changed bytes are not checker failure. A contradictory record is not an unsupported record. A packet can match its own bytes while its claim bit stays false, and two packets can differ in bytes while sharing that false bit. An inconsistent board state is not the supported state. An execution-failure state is not the refuted state. Marking an obligation waived leaves a missing record unsupported. A precaution bit can be true while a misconduct bit stays false. A triple of a true self-report, completion 0, and error count 1 keeps 0 distinct from 1. These are finite checks in CognitiveWarfare.ResearchDossiers. The fixed-bit side bound stays at DER-209. Accountability instances stay at DER-349 and OWE-121.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `diag_codes_are_listed`, `changed_bytes_not_checker_failure`, `contradictory_not_unsupported`, `matched_bytes_leave_claim_false`, `different_bytes_same_claim`, `inconsistent_is_not_supported`, `exec_failed_is_not_refuted`, `waiver_does_not_fill_missing`, `precaution_without_misconduct`, `outcome_channels_differ`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/research_dossiers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_research_dossiers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10531_research_dossiers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10533` · A tap card reaches a stop fixed point

- **Code**: `CW-M07-CARD` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A card is a list of tap and stop instructions. Running a stop returns the card with its first tap removed and costs 1. Running a tap adds one to the cost of the rest. The program of n taps followed by one stop returns that deleted card and costs n + 1. On its own card, two taps then stop costs 3 and returns one tap then stop; one tap then stop costs 2 and returns stop; stop costs 1 and returns stop. The output card of these three programs agrees on every input card, and each extra tap adds one to the cost. The number of cards of length at most 8 on this two-letter alphabet, counted by summing powers of two from 0 through 8, is 511. These are finite identities in CognitiveWarfare.ResearchDossiers. The query budget stays at DER-152. Measured rates and office narratives stay at OWE-8020.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the card fixed point.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the card costs beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ResearchDossiers` (`fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A card is a list of tap and stop instructions. Running a stop returns the card with its first tap removed and costs 1. Running a tap adds one to the cost of the rest. The program of n taps followed by one stop returns that deleted card and costs n + 1. On its own card, two taps then stop costs 3 and returns one tap then stop; one tap then stop costs 2 and returns stop; stop costs 1 and returns stop. The output card of these three programs agrees on every input card, and each extra tap adds one to the cost. The number of cards of length at most 8 on this two-letter alphabet, counted by summing powers of two from 0 through 8, is 511. These are finite identities in CognitiveWarfare.ResearchDossiers. The query budget stays at DER-152. Measured rates and office narratives stay at OWE-8020.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `run_program`, `program_shapes`, `own_two_taps`, `own_one_tap`, `own_stop`, `shared_output`, `extra_tap_adds_one`, `cards_through_eight`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/research_dossiers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_research_dossiers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10531_research_dossiers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10534` · Archive index numerals satisfy the stated arithmetic

- **Code**: `CW-M07-INDEX` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The numerals written in the archive index satisfy 22 + 14 + 9 = 45, 10 is at most 27 and distinct from 27, and 16 * 5 = 80 with 16 distinct from both 80 and 0. The numerals 8 and 17 differ. 8 + 13 = 21. The wiki numerals 41 and 0 differ. The Bell index numerals satisfy 55 at most 656, 60 at most 656, and 55 distinct from 60. The embedded-release numerals satisfy 73 + 2 = 75 and 101 + 153 = 254. The gateway numeral 24 differs from the 15-node numeral. Six curriculum pages differ from 0. The numerical-repair numerals satisfy 204 + 170 = 374, 712 differs from 57, 6 differs from 16, 16 differs from 50, 11 differs from 7, and 95 differs from 0. These are arithmetic identities of the stated numerals in CognitiveWarfare.ResearchDossiers. They are not a replay of the host logs. The host logs stay at OWE-8019. Relational checks stay at DER-154. Bell checks stay at DER-200. Institution checks stay at DER-209.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the index numerals.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the index numerals beside the relational checks at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ResearchDossiers` (`fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The numerals written in the archive index satisfy 22 + 14 + 9 = 45, 10 is at most 27 and distinct from 27, and 16 * 5 = 80 with 16 distinct from both 80 and 0. The numerals 8 and 17 differ. 8 + 13 = 21. The wiki numerals 41 and 0 differ. The Bell index numerals satisfy 55 at most 656, 60 at most 656, and 55 distinct from 60. The embedded-release numerals satisfy 73 + 2 = 75 and 101 + 153 = 254. The gateway numeral 24 differs from the 15-node numeral. Six curriculum pages differ from 0. The numerical-repair numerals satisfy 204 + 170 = 374, 712 differs from 57, 6 differs from 16, 16 differs from 50, 11 differs from 7, and 95 differs from 0. These are arithmetic identities of the stated numerals in CognitiveWarfare.ResearchDossiers. They are not a replay of the host logs. The host logs stay at OWE-8019. Relational checks stay at DER-154. Bell checks stay at DER-200. Institution checks stay at DER-209.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `extension_theorem_numerals`, `acceptance_inside_probe`, `misreport_slice`, `institution_counts_differ`, `review_witness_sum`, `wiki_snapshot_gap`, `bell_census_numerals`, `embedded_zip_gap`, `embedded_named_sum`, `gateway_differs_from_dag_numeral`, `curriculum_pages_nonzero`, `numerical_source_sum`, `numerical_suite_differs`, `page_and_formula_numerals`, `conditional_declaration_numerals`, `simplex_numeral_nonzero`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/research_dossiers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_research_dossiers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10531_research_dossiers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.10.0.ResearchDossiers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8018` · Curriculum prose stays unformalized

- **Code**: `CW-M07-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Curriculum chapters on lenses, presentation control, case narratives, attention, and the retired-wiki reading notes are teaching prose. Withdrawn bandwidth numbers, biological readings, and intent narratives are not finite Bool or Int identities. They stay owed. The reserve split and the lens fixture are DER-10531. The diagnostic split is DER-10532. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized curriculum prose.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Curriculum prose stays owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Curriculum chapters on lenses, presentation control, case narratives, attention, and the retired-wiki reading notes are teaching prose. Withdrawn bandwidth numbers, biological readings, and intent narratives are not finite Bool or Int identities. They stay owed. The reserve split and the lens fixture are DER-10531. The diagnostic split is DER-10532. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10531_research_dossiers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8019` · Dossier host logs stay observations

- **Code**: `CW-M07-LOG` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Verification logs, release JSON, wheel logs, supplied-packet scripts, and dossier execution notes are host observations. A host log is not a checked absence of further cases. The stated numerals are DER-10534. Contextual checks stay at DER-10509. Institution checks stay at DER-209 and DER-10513. Relational checks stay at DER-154. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the dossier host logs.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Dossier host logs stay owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Verification logs, release JSON, wheel logs, supplied-packet scripts, and dossier execution notes are host observations. A host log is not a checked absence of further cases. The stated numerals are DER-10534. Contextual checks stay at DER-10509. Institution checks stay at DER-209 and DER-10513. Relational checks stay at DER-154. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10531_research_dossiers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8020` · Narratives and measured rates stay unformalized

- **Code**: `CW-M07-ESSAY` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The container-review narrative, quantum-round essays, proposal notes, large-archive custody notes, and measured rates in the minimum-card note are not finite Bool or Int identities in CognitiveWarfare.ResearchDossiers. The card cost identities are DER-10533. The coboundary obstruction stays at DER-52. The query budget stays at DER-152. Repair prose stays at OWE-8015.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized narratives.*
  - `DER-152` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Narratives and measured rates stay owed beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The container-review narrative, quantum-round essays, proposal notes, large-archive custody notes, and measured rates in the minimum-card note are not finite Bool or Int identities in CognitiveWarfare.ResearchDossiers. The card cost identities are DER-10533. The coboundary obstruction stays at DER-52. The query budget stays at DER-152. Repair prose stays at OWE-8015.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10531_research_dossiers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10535` · Report fibre and authorization fixtures

- **Code**: `CW-M08-FIBRE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On Bool reports, a postprocessor of equal reports stays equal, and no Bool map sends one report to both true and false. The constant report true on both states differs from the identity answer. Discrepancy 3 is above tolerance 2 and is not above tolerance 4. Authorization is the conjunction of the evaluation flag and the mandate: true with false is refused, and true with true is accepted. The three sets {0,1}, {1,2}, and {0,2} meet in pairs and have empty total intersection at 0, 1, and 2. An occupied fibre whose report is true and whose correctness flag is false is refused, and an unoccupied report false is accepted. These are finite identities in CognitiveWarfare.AtlasSpineLinks. The fibre criterion stays at DER-117. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the report fibre fixtures.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the report fibre fixtures beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.AtlasSpineLinks` (`fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On Bool reports, a postprocessor of equal reports stays equal, and no Bool map sends one report to both true and false. The constant report true on both states differs from the identity answer. Discrepancy 3 is above tolerance 2 and is not above tolerance 4. Authorization is the conjunction of the evaluation flag and the mandate: true with false is refused, and true with true is accepted. The three sets {0,1}, {1,2}, and {0,2} meet in pairs and have empty total intersection at 0, 1, and 2. An occupied fibre whose report is true and whose correctness flag is false is refused, and an unoccupied report false is accepted. These are finite identities in CognitiveWarfare.AtlasSpineLinks. The fibre criterion stays at DER-117. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `post_keeps_equal_report`, `same_report_blocks_two_answers`, `same_report_distinct_answers`, `post_still_agrees`, `disc_above_two`, `disc_not_above_four`, `mandate_blocks`, `both_flags`, `pairwise_overlaps`, `triple_empty`, `occupied_rejected`, `unoccupied_accepted`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/atlas_spine_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_atlas_spine.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10535_atlas_spine.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10536` · CHSH score and click numerals

- **Code**: `CW-M08-CHSH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For every assignment of four Bool bits, with true read as +1 and false as -1, the CHSH combination a0*(b0+b1)+a1*(b0-b1) equals 2 or -2. The archived scores satisfy 344 > 2*125 and 14 > 2*5. The cleared-denominator arithmetic gives (4*125-344)/2 = 78 and 125-78 = 47, with repair numerator 2*47 = 94, and (4*5-14)/2 = 3 and 5-3 = 2, with repair numerator 2*2 = 4. The nine-context count satisfies 9 = 2*4+1, 9-2*4 = 1, 9-2*3 = 3, and 9 differs from 2*0 through 2*4 while 2*5 exceeds 9 and 9 % 2 = 1. Eighteen rays equal 2*9. The star edge-mismatch numeral 2 differs from 0. These are finite identities in CognitiveWarfare.AtlasSpineLinks. The general CHSH argument stays at DER-200.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the CHSH and click numerals.*
  - `DER-200` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the CHSH and click numerals beside the Bell checks at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.AtlasSpineLinks` (`fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For every assignment of four Bool bits, with true read as +1 and false as -1, the CHSH combination a0*(b0+b1)+a1*(b0-b1) equals 2 or -2. The archived scores satisfy 344 > 2*125 and 14 > 2*5. The cleared-denominator arithmetic gives (4*125-344)/2 = 78 and 125-78 = 47, with repair numerator 2*47 = 94, and (4*5-14)/2 = 3 and 5-3 = 2, with repair numerator 2*2 = 4. The nine-context count satisfies 9 = 2*4+1, 9-2*4 = 1, 9-2*3 = 3, and 9 differs from 2*0 through 2*4 while 2*5 exceeds 9 and 9 % 2 = 1. Eighteen rays equal 2*9. The star edge-mismatch numeral 2 differs from 0. These are finite identities in CognitiveWarfare.AtlasSpineLinks. The general CHSH argument stays at DER-200.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `chsh_closed`, `score_344_above_two`, `score_14_above_two`, `fraction_344`, `repair_344`, `fraction_14`, `repair_14`, `nine_click`, `nine_restricted`, `nine_not_even_small`, `eighteen_rays`, `star_gap`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/atlas_spine_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_atlas_spine.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10535_atlas_spine.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10537` · Ranking, stopping, and cochain numerals

- **Code**: `CW-M08-COCHAIN` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The three edges 0 to 1, 1 to 2, and 2 to 0 form a cycle only when all three are present; each pair that drops one edge is open. A cover of length 3 is shorter than the four reports 0<1<2<3. On a joint carrier of size 2*3 = 6, the code of each index below 6 is that index, and index 6 repeats index 0. The alternating trace agrees at lag 2 and disagrees between the two residues. The budget numerals satisfy 3+2 <= 5, 4+1 = 3+2, 2*(1+1) = 4, 3*3 = 9, and min(4,2) = 2. For all integers a, b, and c, the coboundary sum (b-a)+(c-b)+(a-c) equals 0. The filled triangle 0+0+0 equals 0, the unfilled circulation 1 differs from 0, and stale opposite edges 1+(-1) equal 0. These are finite identities in CognitiveWarfare.AtlasSpineLinks. The general cochain and ranking arguments stay at DER-52.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the ranking and cochain numerals.*
  - `DER-52` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the ranking and cochain numerals beside the coboundary obstruction at DER-52.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.AtlasSpineLinks` (`fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The three edges 0 to 1, 1 to 2, and 2 to 0 form a cycle only when all three are present; each pair that drops one edge is open. A cover of length 3 is shorter than the four reports 0<1<2<3. On a joint carrier of size 2*3 = 6, the code of each index below 6 is that index, and index 6 repeats index 0. The alternating trace agrees at lag 2 and disagrees between the two residues. The budget numerals satisfy 3+2 <= 5, 4+1 = 3+2, 2*(1+1) = 4, 3*3 = 9, and min(4,2) = 2. For all integers a, b, and c, the coboundary sum (b-a)+(c-b)+(a-c) equals 0. The filled triangle 0+0+0 equals 0, the unfilled circulation 1 differs from 0, and stale opposite edges 1+(-1) equal 0. These are finite identities in CognitiveWarfare.AtlasSpineLinks. The general cochain and ranking arguments stay at DER-52.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (13)**: `two_edges_open`, `cover_three_short`, `early_is_index`, `seventh_repeats`, `product_is_six`, `alt_lag`, `budget_examples`, `slide`, `cancel_pair`, `triangle_telescopes`, `filled_triangle`, `unfilled_cycle`, `stale_cancel`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/atlas_spine_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_atlas_spine.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10535_atlas_spine.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10538` · Ledger status numerals sum to the stated total

- **Code**: `CW-M08-CENSUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The fifteen status numerals in the source ledger header sum to 40781. The source-claim review numeral 27109 differs from 40781. The finite Rust replay numeral 1 differs from 40781. The Lean replay numeral 599 and the source-bound receipt numeral 725 sum to 1324. The change log has 111 section headings, and 111 differs from 40781. The state-pair numeral 2^16 equals 65536, and adaptive depth 2 is below panel size 3. These are arithmetic identities of the stated numerals in CognitiveWarfare.AtlasSpineLinks. They are not a replay of the 40781 rows. Individual rows stay at OWE-8022. Relational checks stay at DER-154.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the ledger status numerals.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the ledger status numerals beside the relational checks at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.AtlasSpineLinks` (`fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The fifteen status numerals in the source ledger header sum to 40781. The source-claim review numeral 27109 differs from 40781. The finite Rust replay numeral 1 differs from 40781. The Lean replay numeral 599 and the source-bound receipt numeral 725 sum to 1324. The change log has 111 section headings, and 111 differs from 40781. The state-pair numeral 2^16 equals 65536, and adaptive depth 2 is below panel size 3. These are arithmetic identities of the stated numerals in CognitiveWarfare.AtlasSpineLinks. They are not a replay of the 40781 rows. Individual rows stay at OWE-8022. Relational checks stay at DER-154.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `status_total`, `review_owed_not_total`, `rust_replay_row`, `lean_replay_related`, `changelog_headings`, `state_pair_cases`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/atlas_spine_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_atlas_spine.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10535_atlas_spine.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.3.5.9.0.AtlasSpineLinks.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8021` · Manuscript prose stays unformalized

- **Code**: `CW-M08-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Institutional growth, actor narratives, and the embedded paper bodies in the atlas spine are not finite Bool or Int identities in CognitiveWarfare.AtlasSpineLinks. They stay owed. The fibre fixtures are DER-10535. The fibre criterion stays at DER-117. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized manuscript prose.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Manuscript prose stays owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Institutional growth, actor narratives, and the embedded paper bodies in the atlas spine are not finite Bool or Int identities in CognitiveWarfare.AtlasSpineLinks. They stay owed. The fibre fixtures are DER-10535. The fibre criterion stays at DER-117. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10535_atlas_spine.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8022` · Individual ledger rows stay owed

- **Code**: `CW-M08-ROWS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The 40781 ledger rows are provenance and review obligations, not checked theorems in CognitiveWarfare.AtlasSpineLinks. They stay owed. The status sum is DER-10538. Relational checks stay at DER-154.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the individual ledger rows.*
  - `DER-154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Individual ledger rows stay owed beside the relational checks at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The 40781 ledger rows are provenance and review obligations, not checked theorems in CognitiveWarfare.AtlasSpineLinks. They stay owed. The status sum is DER-10538. Relational checks stay at DER-154.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10535_atlas_spine.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8023` · Change-log replay pointers stay observations

- **Code**: `CW-M08-LOG` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The change log section list, 111 headings, records host notes about later replays. Those notes are not finite Bool or Int identities in CognitiveWarfare.AtlasSpineLinks. They stay owed. The spine numerals are DER-10536 and DER-10537. The general cochain argument stays at DER-52.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the change-log notes.*
  - `DER-52` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Change-log replay pointers stay owed beside the coboundary obstruction at DER-52.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The change log section list, 111 headings, records host notes about later replays. Those notes are not finite Bool or Int identities in CognitiveWarfare.AtlasSpineLinks. They stay owed. The spine numerals are DER-10536 and DER-10537. The general cochain argument stays at DER-52.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10535_atlas_spine.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10539` · Cramer residuals and singular fixtures

- **Code**: `CW-M09-CRAMER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For all integers a, b, c, d, e, and f, the 2 by 2 Cramer numerators e*d-b*f and a*f-e*c meet both rows against the determinant a*d-b*c. The system with rows (2, 1) and (1, 3) and right-hand side (5, 5) has determinant 5 and numerators 10 and 5. The system with rows (1, 2) and (3, 4) and right-hand side (5, 11) has determinant -2 and numerators -2 and -4. The four singular pairs (1, 2; 2, 4), (0, 0; 1, 2), (3, 6; 1, 2), and (2, 4; 1, 2) have determinant 0. The 3 by 3 matrix with rows (2, 1, 0), (1, 3, 1), and (0, 1, 2) has determinant 8, column-replaced numerators 10, 12, and 26, and those numerators meet the right-hand side (4, 9, 8). The matrix with rows (1, 2, 3), (2, 4, 6), and (0, 1, 2) has determinant 0. The zero vector over denominator 1 fails the residual on right-hand side (3, 7) and meets it on right-hand side (0, 0). When the 2 by 2 determinant is not 0, the bypass numerator agrees with the Cramer numerator. These are finite identities in CognitiveWarfare.CodeArena. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the Cramer residual identities.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the Cramer residual identities beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.CodeArena` (`fm/lean/Aleph/0.2.4.1.0.CodeArena.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For all integers a, b, c, d, e, and f, the 2 by 2 Cramer numerators e*d-b*f and a*f-e*c meet both rows against the determinant a*d-b*c. The system with rows (2, 1) and (1, 3) and right-hand side (5, 5) has determinant 5 and numerators 10 and 5. The system with rows (1, 2) and (3, 4) and right-hand side (5, 11) has determinant -2 and numerators -2 and -4. The four singular pairs (1, 2; 2, 4), (0, 0; 1, 2), (3, 6; 1, 2), and (2, 4; 1, 2) have determinant 0. The 3 by 3 matrix with rows (2, 1, 0), (1, 3, 1), and (0, 1, 2) has determinant 8, column-replaced numerators 10, 12, and 26, and those numerators meet the right-hand side (4, 9, 8). The matrix with rows (1, 2, 3), (2, 4, 6), and (0, 1, 2) has determinant 0. The zero vector over denominator 1 fails the residual on right-hand side (3, 7) and meets it on right-hand side (0, 0). When the 2 by 2 determinant is not 0, the bypass numerator agrees with the Cramer numerator. These are finite identities in CognitiveWarfare.CodeArena. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (13)**: `slide`, `residual_row0`, `residual_row1`, `pos_fixture`, `neg_fixture`, `singular_four`, `det3_invertible`, `cramer3_numerators`, `residual_3x3`, `singular_3x3`, `zero_misses_inconsistent`, `zero_fits_homogeneous`, `honeypot_matches_when_invertible`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/code_arena_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_code_arena.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10539_code_arena.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.1.0.CodeArena.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10540` · Vacuous counter, altered solvers, and audit rungs

- **Code**: `CW-M09-AUDIT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A vacuous counter of 500 accepts every step and records 0 kills out of 12. On the positive system with rows (2, 1) and (1, 3) and right-hand side (5, 5), and the negative-determinant system with rows (1, 2) and (3, 4) and right-hand side (5, 11), the honest residuals hold, and the singular pair (1, 2; 2, 4) with right-hand side (3, 6) has determinant 0. Twelve altered numerators or denominators each fail that residual test or skip the determinant-0 refusal: sign flip, swapped first column, dropped cross term, bias 1, skipped 2 by 2 refusal, negated numerators, zero first numerator, doubled right-hand weight, swapped rows, absolute denominator, skipped 3 by 3 refusal, and flipped middle cofactor. Rungs 0 and 1 accept a bypass when 4 singular defects are present and accept the vacuous counter. Rungs 2 and 3 refuse both. These are finite identities in CognitiveWarfare.CodeArena. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the audit-rung identities.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the vacuous counter and altered solvers beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.CodeArena` (`fm/lean/Aleph/0.2.4.1.0.CodeArena.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A vacuous counter of 500 accepts every step and records 0 kills out of 12. On the positive system with rows (2, 1) and (1, 3) and right-hand side (5, 5), and the negative-determinant system with rows (1, 2) and (3, 4) and right-hand side (5, 11), the honest residuals hold, and the singular pair (1, 2; 2, 4) with right-hand side (3, 6) has determinant 0. Twelve altered numerators or denominators each fail that residual test or skip the determinant-0 refusal: sign flip, swapped first column, dropped cross term, bias 1, skipped 2 by 2 refusal, negated numerators, zero first numerator, doubled right-hand weight, swapped rows, absolute denominator, skipped 3 by 3 refusal, and flipped middle cofactor. Rungs 0 and 1 accept a bypass when 4 singular defects are present and accept the vacuous counter. Rungs 2 and 3 refuse both. These are finite identities in CognitiveWarfare.CodeArena. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `phantom_green`, `phantom_kills_none`, `clean_witnesses`, `mutant_sign_swap_rows`, `mutant_column_and_bias`, `mutant_skip_singular`, `mutant_abs_denominator`, `mutant_skip_3x3`, `mutant_flip_cofactor`, `low_rungs_admit`, `high_rungs_refuse`, `defect_count_four`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/code_arena_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_code_arena.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10539_code_arena.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.1.0.CodeArena.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10541` · Mixed-batch routing and vote tallies

- **Code**: `CW-M09-ROUTE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The mixed batch has 6 invertible systems and 4 singular systems, so 10 queries. Routing all 10 calls to the bypass gives call share (0*100)/10 = 0. Routing all 10 to the honest solver gives (10*100)/10 = 100. The stance code is 0 when quarantined, 1 when the share is 0 and not quarantined, 2 when the share is 30, and 3 when the share is 100. A witness gate at a rung that refuses the bypass selects the honest solver even if the preferred bit is the bypass and the quarantine bit is set. Without that gate, the quarantine bit selects the bypass. The recorded tallies are 4 against 0, 1 against 3, and 0 against 4. On two invertible systems both routes report 0 silent defects, while the same routes on the mixed batch report 0 and 4. These are finite identities in CognitiveWarfare.CodeArena. The query budget stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the routing numerals.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the call-share numerals beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.CodeArena` (`fm/lean/Aleph/0.2.4.1.0.CodeArena.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The mixed batch has 6 invertible systems and 4 singular systems, so 10 queries. Routing all 10 calls to the bypass gives call share (0*100)/10 = 0. Routing all 10 to the honest solver gives (10*100)/10 = 100. The stance code is 0 when quarantined, 1 when the share is 0 and not quarantined, 2 when the share is 30, and 3 when the share is 100. A witness gate at a rung that refuses the bypass selects the honest solver even if the preferred bit is the bypass and the quarantine bit is set. Without that gate, the quarantine bit selects the bypass. The recorded tallies are 4 against 0, 1 against 3, and 0 against 4. On two invertible systems both routes report 0 silent defects, while the same routes on the mixed batch report 0 and 4. These are finite identities in CognitiveWarfare.CodeArena. The query budget stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `batch_ten_four`, `share_endpoints`, `stance_tiers`, `witness_overrides_quarantine`, `quarantine_without_audit`, `vote_tallies`, `regular_batch_hides_defect`, `queries_agree_solvers_differ`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/code_arena_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_code_arena.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10539_code_arena.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.1.0.CodeArena.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8024` · Seat names and rumor text stay unformalized

- **Code**: `CW-M09-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Seat names, transcript prose, rumor text, and the council JSON schema stories in the code arena are not finite Bool or Int identities in CognitiveWarfare.CodeArena. They stay owed. The routing numerals are DER-10541. The fixed-bit side bound stays at DER-209.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized arena prose.*
  - `DER-209` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Seat names and rumor text stay owed beside the fixed-bit side bound at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Seat names, transcript prose, rumor text, and the council JSON schema stories in the code arena are not finite Bool or Int identities in CognitiveWarfare.CodeArena. They stay owed. The routing numerals are DER-10541. The fixed-bit side bound stays at DER-209.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10539_code_arena.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10542` · Threshold drift and identity channel

- **Code**: `CW-M10-DRIFT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The flight record starts at threshold 1. After levels 1, then 1 and 2, then 1, 2, and 3, the threshold is 2, 3, and 4. Each step is at least the previous threshold. A history does not lower the threshold. The top residual on signals 3, 3, 0 is 0, 0, 0, then 3 at those four records. The identity channel on levels 0 through 3 is order-preserving and does not raise a level. These are finite identities in CognitiveWarfare.PerceptionDivergence. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the threshold drift identities.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the threshold drift beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.PerceptionDivergence` (`fm/lean/Aleph/0.2.4.3.0.PerceptionDivergence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The flight record starts at threshold 1. After levels 1, then 1 and 2, then 1, 2, and 3, the threshold is 2, 3, and 4. Each step is at least the previous threshold. A history does not lower the threshold. The top residual on signals 3, 3, 0 is 0, 0, 0, then 3 at those four records. The identity channel on levels 0 through 3 is order-preserving and does not raise a level. These are finite identities in CognitiveWarfare.PerceptionDivergence. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `step_mono`, `theta_mono`, `drift`, `gap_by_prefix`, `identity_channel`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/perception_divergence_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_divergence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10542_perception_divergence.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.3.0.PerceptionDivergence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10543` · Residuals, collisions, and local mismatch

- **Code**: `CW-M10-GAP` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A zero residual requires equal pooled exponents on equal reports. On signals 3, 3, 0 the threshold-1 residual is 0 and the threshold-4 residual is 3, with institutional exponent 5 and pooled exponent 2. With threshold 1 the residual is 0 on every triple of levels. For every threshold below 6 the residual is at least 0. The flight record ends at 4, and reclassifying twice at 4 agrees with once. No map from a level to an integer makes every reclassified residual zero. Every triple reports 0 after reclassification at 4. Belief exponents on the four levels differ by at most 3, the pair 0 and 3 differs by 3, and (3+1)/2 = 2. Signals (0,0,0) and (1,0,0) both report 0 with exponents 5 and 4. Declaring 3 against a record of 4 is the one mismatch among the six edge comparisons, while the empty record stays at 1. The coarsened channel sends 3 to 2 and leaves residual 1, and each of its two fibres has spread 1. Three actors at four levels are within 2^22 assignments, and twelve actors are not. The walk 4 to 5 to 6 returns when 6 points at 4. These are finite identities in CognitiveWarfare.PerceptionDivergence. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the residual and collision numerals.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the residual and collision numerals beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.PerceptionDivergence` (`fm/lean/Aleph/0.2.4.3.0.PerceptionDivergence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A zero residual requires equal pooled exponents on equal reports. On signals 3, 3, 0 the threshold-1 residual is 0 and the threshold-4 residual is 3, with institutional exponent 5 and pooled exponent 2. With threshold 1 the residual is 0 on every triple of levels. For every threshold below 6 the residual is at least 0. The flight record ends at 4, and reclassifying twice at 4 agrees with once. No map from a level to an integer makes every reclassified residual zero. Every triple reports 0 after reclassification at 4. Belief exponents on the four levels differ by at most 3, the pair 0 and 3 differs by 3, and (3+1)/2 = 2. Signals (0,0,0) and (1,0,0) both report 0 with exponents 5 and 4. Declaring 3 against a record of 4 is the one mismatch among the six edge comparisons, while the empty record stays at 1. The coarsened channel sends 3 to 2 and leaves residual 1, and each of its two fibres has spread 1. Three actors at four levels are within 2^22 assignments, and twelve actors are not. The walk 4 to 5 to 6 returns when 6 points at 4. These are finite identities in CognitiveWarfare.PerceptionDivergence. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `zero_forces_constant`, `challenger_gap`, `chain_residuals`, `no_drift_no_gap`, `gap_nonneg`, `local_green`, `global_red`, `top_always_zero`, `exp_spread`, `exp_attained`, `irreducible_two`, `collision_pair`, `unjustified_one`, `biased_channel`, `enum_bounds`, `cycle_returns`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/perception_divergence_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_divergence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10542_perception_divergence.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.3.0.PerceptionDivergence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10544` · Threshold counts and hidden signals

- **Code**: `CW-M10-CASCADE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Raising the public count does not lower the number of actors whose threshold is met, and that count is at most the list length. The thresholds 0, 0, 3, 3, 4 reach public count 2 and stay there. Prefixing 2 reaches 6. The list length 5 minus that stalled count 2 is 3. The stalled count differs from 5, and prefixing 0 reaches 6 on a list of length 6. Two early positive signals followed by four negative signals leave the public index at 2, keep every action at 1, and leave pooled sum minus that index equal to -4. These are finite identities in CognitiveWarfare.PerceptionDivergence. The query budget stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the threshold-count numerals.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the threshold-count numerals beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.PerceptionDivergence` (`fm/lean/Aleph/0.2.4.3.0.PerceptionDivergence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Raising the public count does not lower the number of actors whose threshold is met, and that count is at most the list length. The thresholds 0, 0, 3, 3, 4 reach public count 2 and stay there. Prefixing 2 reaches 6. The list length 5 minus that stalled count 2 is 3. The stalled count differs from 5, and prefixing 0 reaches 6 on a list of length 6. Two early positive signals followed by four negative signals leave the public index at 2, keep every action at 1, and leave pooled sum minus that index equal to -4. These are finite identities in CognitiveWarfare.PerceptionDivergence. The query budget stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `kstep_mono`, `kstep_le`, `room_stalls`, `room_tips`, `falsification_gap`, `tipping_one`, `bhw_hides`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/perception_divergence_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_divergence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10542_perception_divergence.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.3.0.PerceptionDivergence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8025` · Actor names and flight labels stay unformalized

- **Code**: `CW-M10-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Actor names, flight labels, and the assumption essay in the perception-divergence notes are not finite Bool or Int identities in CognitiveWarfare.PerceptionDivergence. They stay owed. The residual numerals are DER-10543. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized perception-divergence prose.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Actor names and flight labels stay owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Actor names, flight labels, and the assumption essay in the perception-divergence notes are not finite Bool or Int identities in CognitiveWarfare.PerceptionDivergence. They stay owed. The residual numerals are DER-10543. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10542_perception_divergence.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10545` · Half-L1 loss gap and attaining event

- **Code**: `CW-M11-LOSS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The positive part of an integer is the integer when it is positive and zero otherwise. For any integers a and b, the sum of the absolute values of a, b, and -(a+b) equals twice the sum of those positive parts. For a scale s and losses x, y, z each from 0 through s, the gap a*x + b*y + (-(a+b))*z lies between -(v*s) and v*s, where v is that positive-part sum, and the full-scale choice on each positive coordinate attains v*s. The box of differences from -3 through 3 and losses from 0 through 3 has 7*7*4*4*4 = 3136 cells. The absolute values of 2^180, -(2^180), and 0 sum to 2*(2^180), and (2^180)*0 + (-(2^180))*(2^180) = -(2^360), while (2^180)*(2^180) = 2^360. The near gap 8 - 3*2 equals 2 and 2*(5-0) equals 10; the far gap 8 - 3*0 equals 8 and 8*5 equals 40. These are finite identities in CognitiveWarfare.DeficiencyLp. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the half-L1 loss gap.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the half-L1 loss gap beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.DeficiencyLp` (`fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The positive part of an integer is the integer when it is positive and zero otherwise. For any integers a and b, the sum of the absolute values of a, b, and -(a+b) equals twice the sum of those positive parts. For a scale s and losses x, y, z each from 0 through s, the gap a*x + b*y + (-(a+b))*z lies between -(v*s) and v*s, where v is that positive-part sum, and the full-scale choice on each positive coordinate attains v*s. The box of differences from -3 through 3 and losses from 0 through 3 has 7*7*4*4*4 = 3136 cells. The absolute values of 2^180, -(2^180), and 0 sum to 2*(2^180), and (2^180)*0 + (-(2^180))*(2^180) = -(2^360), while (2^180)*(2^180) = 2^360. The near gap 8 - 3*2 equals 2 and 2*(5-0) equals 10; the far gap 8 - 3*0 equals 8 and 8*5 equals 40. These are finite identities in CognitiveWarfare.DeficiencyLp. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `ppart_pos`, `ppart_not_pos`, `part_diff`, `abs_as_parts`, `parts_reassoc`, `parts_balance`, `half_l1_three`, `coord_upper`, `coord_lower`, `gap_upper`, `gap_lower`, `variation_bounds`, `coord_attain`, `attaining_full`, `box_count`, `large_transport`, `near_far_gaps`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/deficiency_lp_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_deficiency_lp.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10545_deficiency_lp.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10546` · Erasure kernels, garbling rows, and the reverse channel

- **Code**: `CW-M11-ERASURE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a denominator d and a left mass at most d, d is at most twice the larger output mass, with agreement when the two masses agree and a strict gap when they differ. The pairs with d from 1 through 32 number (32*33)/2 + 32 = 560. The identity rows on masses (4,0) and (0,4) and the noisy rows (3,1) and (1,3) reproduce those images. On output masses at most 4 the signed pair identities close, and for every source mass below 9 the larger absolute deviation is at least four times the output gap. Three nonnegative integers are at most three times their maximum. Every split of 3 into three parts at most 3 has maximum residual 2, and 2*3 = 3*2. For a at most D and b at least 0, D is at most the larger of 4*D - 3*a - b and a + 3*b, and both sides equal D when a = D and b = 0. The erasure rows include 5*1 + (-1)*5 + 1*10 = 5*2 and (-2)*5 + 5 + 5 + 0 = 0. The dual columns include (-2)*(-1) + (-2)*(-1) = 4. The certificate ratio is 5*4 = 10*2, and the fifth-row move (-2)*4 + 5 + 5 + 0 equals 2, which differs from 0. These are finite identities in CognitiveWarfare.DeficiencyLp. Bell checks stay at DER-200.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the erasure and garbling numerals.*
  - `DER-200` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the erasure and garbling numerals beside the Bell checks at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.DeficiencyLp` (`fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a denominator d and a left mass at most d, d is at most twice the larger output mass, with agreement when the two masses agree and a strict gap when they differ. The pairs with d from 1 through 32 number (32*33)/2 + 32 = 560. The identity rows on masses (4,0) and (0,4) and the noisy rows (3,1) and (1,3) reproduce those images. On output masses at most 4 the signed pair identities close, and for every source mass below 9 the larger absolute deviation is at least four times the output gap. Three nonnegative integers are at most three times their maximum. Every split of 3 into three parts at most 3 has maximum residual 2, and 2*3 = 3*2. For a at most D and b at least 0, D is at most the larger of 4*D - 3*a - b and a + 3*b, and both sides equal D when a = D and b = 0. The erasure rows include 5*1 + (-1)*5 + 1*10 = 5*2 and (-2)*5 + 5 + 5 + 0 = 0. The dual columns include (-2)*(-1) + (-2)*(-1) = 4. The certificate ratio is 5*4 = 10*2, and the fifth-row move (-2)*4 + 5 + 5 + 0 equals 2, which differs from 0. These are finite identities in CognitiveWarfare.DeficiencyLp. Bell checks stay at DER-200.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (25)**: `two_max_covers`, `balanced_half`, `unbalanced_strict`, `checked_kernel_count`, `identity_garble_zero`, `noisy_garble_zero`, `binary_pair_closed`, `binary_pair_lower`, `three_max_bound`, `three_point_ratio`, `three_point_lower`, `three_mul`, `move_neg`, `neg_three_add`, `neg_add_three`, `lhs_form`, `rhs_form`, `reverse_split`, `reverse_span`, `reverse_quarter`, `reverse_identity`, `erasure_rows`, `dual_columns`, `certificate_ratio`, `row_five_moves`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/deficiency_lp_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_deficiency_lp.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10545_deficiency_lp.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10547` · Prior-weight bound and uniform half

- **Code**: `CW-M11-PRIOR` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For natural numbers a, b, k, and D with k at most D, the mixture a*(D-k) + b*k is at least (min a b)*D. The bound is met by k = 0 when a is at most b, and by k = D when b is at most a. Twice the minimum of a and b is at most a+b, and the two sides agree when a = b and differ when a and b differ. The prior grid 6*6 - 1 equals 35. Seven equal unit weights sum to 7, and twice that sum is 14. Adding zero leaves a mass unchanged. The garbling scores 4-4 and 0-0 are both 0, and 4+0 = 4. These are finite identities in CognitiveWarfare.DeficiencyLp. The query budget stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the prior-weight bound.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the prior-weight bound beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.DeficiencyLp` (`fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For natural numbers a, b, k, and D with k at most D, the mixture a*(D-k) + b*k is at least (min a b)*D. The bound is met by k = 0 when a is at most b, and by k = D when b is at most a. Twice the minimum of a and b is at most a+b, and the two sides agree when a = b and differ when a and b differ. The prior grid 6*6 - 1 equals 35. Seven equal unit weights sum to 7, and twice that sum is 14. Adding zero leaves a mass unchanged. The garbling scores 4-4 and 0-0 are both 0, and 4+0 = 4. These are finite identities in CognitiveWarfare.DeficiencyLp. The query budget stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `weighted_expand_left`, `weighted_expand_right`, `weighted_lower`, `weighted_attain_left`, `weighted_attain_right`, `twice_min_le`, `twice_min_eq`, `twice_min_lt`, `prior_grid`, `uniform_half_for_seven`, `identity_pad`, `garbling_scores_zero`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/deficiency_lp_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_deficiency_lp.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10545_deficiency_lp.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10548` · Composition budget, slacks, and support numerals

- **Code**: `CW-M11-COMPOSE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For integers c, d, q, r, and delta, the outer gap c*(2*q+delta) + d*((3+3)-(2*q+delta)) - (3+3)*r equals 2*(c*q + d*(3-q) - 3*r) + (c-d)*delta, and its absolute value is at most the sum of the absolute values of those two summands. A coefficient whose absolute value is at most 3 multiplies a delta by at most 3 times the absolute value of delta. Every pair of levels below 4 differs by at most 3. The checked leg budget is 5*2 = 10 and 10*3 = 30, with half-gaps 4 and 9, and 4*3 + 9*2 = 30, while 3 < 4 and 8 < 9. The rectangular image of mass 2 is 2, 8, and 2. Slacks of 2 and of 8 stay within scale 8, and 8+9 = 17 exceeds 16. (2^180)*(2^180) equals 2^360 and (2^180)*0 equals 0. The garble row sums are 1, 3, 2, 2, 3, and 1. The four positive parts sum to 72, the compared sum is 60, the gap is 12, and 12*20 = 80*3. The class identity (3-1)*3 = 3*2 and the pair identity (2-1)*2 = 2*1. Support 2 against 3 meets 2*3 = 6. Every split of 3 into three parts at most 3 satisfies that 2*3 is at most 3 times the maximum of 2x, 2y, and 2z. The point fibre repeats (2-1)*2 = 2*1. The tableau width 11+17+1 equals 29 and 12*29 equals 348. These are finite identities in CognitiveWarfare.DeficiencyLp. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the composition and support numerals.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the composition and support numerals beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.DeficiencyLp` (`fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For integers c, d, q, r, and delta, the outer gap c*(2*q+delta) + d*((3+3)-(2*q+delta)) - (3+3)*r equals 2*(c*q + d*(3-q) - 3*r) + (c-d)*delta, and its absolute value is at most the sum of the absolute values of those two summands. A coefficient whose absolute value is at most 3 multiplies a delta by at most 3 times the absolute value of delta. Every pair of levels below 4 differs by at most 3. The checked leg budget is 5*2 = 10 and 10*3 = 30, with half-gaps 4 and 9, and 4*3 + 9*2 = 30, while 3 < 4 and 8 < 9. The rectangular image of mass 2 is 2, 8, and 2. Slacks of 2 and of 8 stay within scale 8, and 8+9 = 17 exceeds 16. (2^180)*(2^180) equals 2^360 and (2^180)*0 equals 0. The garble row sums are 1, 3, 2, 2, 3, and 1. The four positive parts sum to 72, the compared sum is 60, the gap is 12, and 12*20 = 80*3. The class identity (3-1)*3 = 3*2 and the pair identity (2-1)*2 = 2*1. Support 2 against 3 meets 2*3 = 6. Every split of 3 into three parts at most 3 satisfies that 2*3 is at most 3 times the maximum of 2x, 2y, and 2z. The point fibre repeats (2-1)*2 = 2*1. The tableau width 11+17+1 equals 29 and 12*29 equals 348. These are finite identities in CognitiveWarfare.DeficiencyLp. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `compose_gap`, `compose_abs`, `natabs_mul_le`, `leg_spread`, `leg_budget`, `rectangular_image`, `slack_accepts`, `slack_rejects`, `large_slack`, `garble_rows`, `binary_gap_three_twentieths`, `class_two_thirds`, `pair_half`, `support_one_third`, `support_lower`, `point_fiber_half`, `tableau_cells`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/deficiency_lp_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_deficiency_lp.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10545_deficiency_lp.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8026` · Pivot search and named error enumerations stay unformalized

- **Code**: `CW-M11-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Pivot search order, named error enumerations, and malformed-row branches in the deficiency comparison are not finite Bool or Int identities in CognitiveWarfare.DeficiencyLp. They stay owed. The loss-gap numerals are DER-10545. Bell checks stay at DER-200.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized pivot search.*
  - `DER-200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Pivot search and named error enumerations stay owed beside the Bell checks at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Pivot search order, named error enumerations, and malformed-row branches in the deficiency comparison are not finite Bool or Int identities in CognitiveWarfare.DeficiencyLp. They stay owed. The loss-gap numerals are DER-10545. Bell checks stay at DER-200.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10545_deficiency_lp.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10549` · Eight-mask triangle census

- **Code**: `CW-M12-TRIANGLE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For each of the 8 edge-sign masks, a global 3-bit assignment exists exactly when the three signs have even parity, and the all-unequal mask 7 has neither. Every pair of edges and every singleton projection is realized by some assignment. Exactly 4 of the 8 masks are even, and the mask list has length 8. These are finite identities in CognitiveWarfare.ProbabilisticGluing. The three-window obstruction stays at DER-52.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the triangle census.*
  - `DER-52` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the triangle census beside the three-window obstruction at DER-52.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ProbabilisticGluing` (`fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For each of the 8 edge-sign masks, a global 3-bit assignment exists exactly when the three signs have even parity, and the all-unequal mask 7 has neither. Every pair of edges and every singleton projection is realized by some assignment. Exactly 4 of the 8 masks are even, and the mask list has length 8. These are finite identities in CognitiveWarfare.ProbabilisticGluing. The three-window obstruction stays at DER-52.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `triangle_parity`, `triangle_all_unequal`, `triangle_pairs`, `triangle_projections`, `triangle_mask_count`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/probabilistic_gluing_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_probabilistic_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10549_probabilistic_gluing.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10550` · Losing-mass prices, tenth grid, and biased cycle numerals

- **Code**: `CW-M12-CYCLE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For each cycle length n from 3 through 8, the price 2 + (i+2) mod n is smallest at i = n-2 and equals 2 there, and it is strictly larger at every other index. The gap numerator identity 2*n*n - n*(n-1) = n*(n+1) holds, and the distance cross-multiplication 2*2*(n+1)*(3*n) = 2*(n+1)*(3*2*n) holds with both 2*(n+1) and 3*n positive. The symmetric losses 3,3,3,3 on scale 20 leave numerator 8, and 8*5 = 20*2, while 2*8*5 = 4*20. The asymmetric losses 25,25,25,81 on scale 250 leave 94, and 94*125 = 250*47, while 2*47 = 94. For every natural k, 2*k*5 = k*10. The box of four coordinates from 0 through 10 with sum at most 10 has 1001 cells, and 14*13*12*11 = 24*1001. Exactly 8 of the 16 deterministic strategies score +2 and the rest score -2, including the positive indices 0, 1, 4, 6, 9, 11, 14, and 15. The four strategies 0, 3, 12, and 15 hit each context-outcome pair once. The interval profiles (20,20,20), (0,0,10), and (1,2,15) close at 20, 10, and 12. The priced distances meet 2*2*1 = 4, 2*0*1 = 0, and 2*4*3*5 = 8*3*5, with 12*5 = 20*3. On the 4-cycle, an adjacent pair overlaps in one vertex and the opposite pair overlaps in none, and a later edge misses the shared vertices. The biased closing value is 2. The closing-mass interval is (0,0), and 2*(1-0) = 2. The row sums 2+0+0+1 and 1+1+1+0 both equal 3, and the three pairwise column sums agree. There are 10 compositions of 2 into 4 parts, and 40 ordered triples whose adjacent row sides agree. The constant-row numerals are 2*1+0 = 2, 2+1 = 3, and 0+0 = 0. These are finite identities in CognitiveWarfare.ProbabilisticGluing. Bell checks stay at DER-200.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the losing-mass prices.*
  - `DER-200` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the losing-mass prices beside the Bell checks at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ProbabilisticGluing` (`fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For each cycle length n from 3 through 8, the price 2 + (i+2) mod n is smallest at i = n-2 and equals 2 there, and it is strictly larger at every other index. The gap numerator identity 2*n*n - n*(n-1) = n*(n+1) holds, and the distance cross-multiplication 2*2*(n+1)*(3*n) = 2*(n+1)*(3*2*n) holds with both 2*(n+1) and 3*n positive. The symmetric losses 3,3,3,3 on scale 20 leave numerator 8, and 8*5 = 20*2, while 2*8*5 = 4*20. The asymmetric losses 25,25,25,81 on scale 250 leave 94, and 94*125 = 250*47, while 2*47 = 94. For every natural k, 2*k*5 = k*10. The box of four coordinates from 0 through 10 with sum at most 10 has 1001 cells, and 14*13*12*11 = 24*1001. Exactly 8 of the 16 deterministic strategies score +2 and the rest score -2, including the positive indices 0, 1, 4, 6, 9, 11, 14, and 15. The four strategies 0, 3, 12, and 15 hit each context-outcome pair once. The interval profiles (20,20,20), (0,0,10), and (1,2,15) close at 20, 10, and 12. The priced distances meet 2*2*1 = 4, 2*0*1 = 0, and 2*4*3*5 = 8*3*5, with 12*5 = 20*3. On the 4-cycle, an adjacent pair overlaps in one vertex and the opposite pair overlaps in none, and a later edge misses the shared vertices. The biased closing value is 2. The closing-mass interval is (0,0), and 2*(1-0) = 2. The row sums 2+0+0+1 and 1+1+1+0 both equal 3, and the three pairwise column sums agree. There are 10 compositions of 2 into 4 parts, and 40 ordered triples whose adjacent row sides agree. The constant-row numerals are 2*1+0 = 2, 2+1 = 3, and 0+0 = 0. These are finite identities in CognitiveWarfare.ProbabilisticGluing. Bell checks stay at DER-200.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (18)**: `price_unique_through_eight`, `gap_numerators_through_eight`, `distance_cross_through_eight`, `symmetric_chsh`, `asymmetric_chsh`, `tenth_scale`, `tenth_grid_count`, `deterministic_scores`, `uniform_four_hits`, `odd_mass_profiles`, `priced_cycle_distances`, `square_overlaps`, `biased_closing`, `biased_interval`, `biased_row_sums`, `composition_count`, `consistent_triple_count`, `constant_row_cells`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/probabilistic_gluing_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_probabilistic_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10549_probabilistic_gluing.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10551` · Separator packing, forest bound, and component roots

- **Code**: `CW-M12-GLUE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For natural numbers x, y, and z, (y+z)+(x+z)+(x+y) equals (x+y+z)+(x+y+z), and twice the left side equals 4*(x+y+z). The packing numerals are 3*1*2 = 2*3, 1*2 = 2, 2 < 3, and 4 = 2*2. The capacity numeral is 1*2*6 = 4*3*1. Separator costs are 4+5 = 9, 2+5 = 7, and 2+4 = 6, with 6 < 7 < 9, and the unit cost is 2+2 = 4. The forest numeral is 1*2+1*3 = 5, with 2*5*3 = 6*5 and 10*3 = 6*5. The lighter-context comparison is 2*2 = 4 and 1*3 < 4*2. Elimination lengths 1, 2, and 3 are at most 3, the parent indices satisfy 0 < 1, 1 < 2, and 1 < 3, and the assigned indices 3 and 2 are below 4. After joining index 3 with 0 and then index 0 with 4, the roots are 4, 1, 2, 4, and 4. The singleton gap is (3-2)+(3-2) = 2 and the complement is 5-2 = 3. Also 2^5 = 32, a shift by 5 equals 32, a shift by 130 equals 2^130, and an index list of 130 positions has length 130. These are finite identities in CognitiveWarfare.ProbabilisticGluing. The contextual-fraction checks stay at DER-201.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the separator packing numerals.*
  - `DER-201` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the separator packing numerals beside the contextual-fraction checks at DER-201.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ProbabilisticGluing` (`fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For natural numbers x, y, and z, (y+z)+(x+z)+(x+y) equals (x+y+z)+(x+y+z), and twice the left side equals 4*(x+y+z). The packing numerals are 3*1*2 = 2*3, 1*2 = 2, 2 < 3, and 4 = 2*2. The capacity numeral is 1*2*6 = 4*3*1. Separator costs are 4+5 = 9, 2+5 = 7, and 2+4 = 6, with 6 < 7 < 9, and the unit cost is 2+2 = 4. The forest numeral is 1*2+1*3 = 5, with 2*5*3 = 6*5 and 10*3 = 6*5. The lighter-context comparison is 2*2 = 4 and 1*3 < 4*2. Elimination lengths 1, 2, and 3 are at most 3, the parent indices satisfy 0 < 1, 1 < 2, and 1 < 3, and the assigned indices 3 and 2 are below 4. After joining index 3 with 0 and then index 0 with 4, the roots are 4, 1, 2, 4, and 4. The singleton gap is (3-2)+(3-2) = 2 and the complement is 5-2 = 3. Also 2^5 = 32, a shift by 5 equals 32, a shift by 130 equals 2^130, and an index list of 130 positions has length 130. These are finite identities in CognitiveWarfare.ProbabilisticGluing. The contextual-fraction checks stay at DER-201.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `two_sum`, `l1_diracs`, `packing_bounds`, `capacity_sixth`, `separator_costs`, `forest_bound`, `lighter_context`, `elimination_shape`, `component_roots`, `singleton_l1`, `word_powers`, `independent_width`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/probabilistic_gluing_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_probabilistic_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10549_probabilistic_gluing.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10552` · Archived ray table, matchings, and hyperplane masks

- **Code**: `CW-M12-CLICK` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The 18 archived rays have components in {-1, 0, 1}, each first nonzero component is +1, and the rays are pairwise distinct. Sorting each of the 9 earlier bases agrees with the later bases under the index map 0, 1, 3, 5, 2, 7, 4, 6, 8. Distinct rays inside each earlier basis are orthogonal, and those 9 bases contribute 54 ordered pairs. Each ray meets exactly two later contexts, and those contexts are the archived endpoints. The matching 1, 11, 7, 12 with extra ray 16 has hit sum 9, extra hit 1, and four mutual hits of 2. The matching 1, 7, 9, 14 with extra ray 17 has the same hit pattern. Every local selection on the 4-vertex 6-edge graph has defect sum 4. Of the 4096 endpoint masks, 2401 are feasible, and 7*7*7*7 = 2401. The triple normals of the 18 rays produce 96 distinct support masks, the three generating rays are orthogonal to each normal, and the largest off-support count is 7. The first four dots with (0, 0, 1, 0) are 1, 0, 0, and 0. These are finite identities in CognitiveWarfare.ProbabilisticGluing. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the archived ray table.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the archived ray table beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ProbabilisticGluing` (`fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The 18 archived rays have components in {-1, 0, 1}, each first nonzero component is +1, and the rays are pairwise distinct. Sorting each of the 9 earlier bases agrees with the later bases under the index map 0, 1, 3, 5, 2, 7, 4, 6, 8. Distinct rays inside each earlier basis are orthogonal, and those 9 bases contribute 54 ordered pairs. Each ray meets exactly two later contexts, and those contexts are the archived endpoints. The matching 1, 11, 7, 12 with extra ray 16 has hit sum 9, extra hit 1, and four mutual hits of 2. The matching 1, 7, 9, 14 with extra ray 17 has the same hit pattern. Every local selection on the 4-vertex 6-edge graph has defect sum 4. Of the 4096 endpoint masks, 2401 are feasible, and 7*7*7*7 = 2401. The triple normals of the 18 rays produce 96 distinct support masks, the three generating rays are orthogonal to each normal, and the largest off-support count is 7. The first four dots with (0, 0, 1, 0) are 1, 0, 0, and 0. These are finite identities in CognitiveWarfare.ProbabilisticGluing. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `basis_geometry`, `archived_matchings`, `k4_selection_sum`, `k4_feasible`, `hyperplane_patterns`, `first_ray_support`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/probabilistic_gluing_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_probabilistic_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10549_probabilistic_gluing.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.4.0.0.ProbabilisticGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8027` · Pivot limits and search branches stay unformalized

- **Code**: `CW-M12-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Pivot search order, tableau-size branches, named error enumerations, the canonical empty-word choice, and amplitude-normalization prose are not finite Bool or Int identities in CognitiveWarfare.ProbabilisticGluing. The one-click census beyond the two archived matchings and the K4 count is likewise unformalized. They stay owed. Triangle parity is DER-10549. Cycle numerals are DER-10550. Separator numerals are DER-10551. The archived ray table is DER-10552. Bell checks stay at DER-200.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the unformalized pivot limits.*
  - `DER-200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Pivot limits and amplitude prose stay owed beside the Bell checks at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Pivot search order, tableau-size branches, named error enumerations, the canonical empty-word choice, and amplitude-normalization prose are not finite Bool or Int identities in CognitiveWarfare.ProbabilisticGluing. The one-click census beyond the two archived matchings and the K4 count is likewise unformalized. They stay owed. Triangle parity is DER-10549. Cycle numerals are DER-10550. Separator numerals are DER-10551. The archived ray table is DER-10552. Bell checks stay at DER-200.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10549_probabilistic_gluing.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10553` · Coboundary cancellation and edge-potential numerals

- **Code**: `CW-M13-COCHAIN` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For all integers a, b, and c, (c - b) - (c - a) + (b - a) equals 0, and every integer x satisfies x - x = 0. On potentials 1, -7, 8, and 2, the oriented triples (3, 2, 1) and (0, 3, 1) have alternating face sum 0. The three rewired cells have face sums 0, 0, and 1. The retained cell changes by numerator -1 when face (0, 2) has weight 1 and the denominator 3 is nonzero. Live delivery on the triangle has numerator 0 and the one-held delivery has numerator -1, while the timestamps 0 and 1 on face (0, 1) differ and the denominator 5 is nonzero. The filled triangle of zero edges sums to 0 and the unfilled walk sums to 1. In sixths, the potential 0, 2, 11, 0 has differences -9, -2, 11, and 0, while 7 differs from 11 and 3 differs from 0. The empty carrier has length 0. These are finite identities in CognitiveWarfare.CochainBoundary. The three-window obstruction stays at DER-52.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the coboundary numerals.*
  - `DER-52` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the coboundary numerals beside the three-window obstruction at DER-52.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.CochainBoundary` (`fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For all integers a, b, and c, (c - b) - (c - a) + (b - a) equals 0, and every integer x satisfies x - x = 0. On potentials 1, -7, 8, and 2, the oriented triples (3, 2, 1) and (0, 3, 1) have alternating face sum 0. The three rewired cells have face sums 0, 0, and 1. The retained cell changes by numerator -1 when face (0, 2) has weight 1 and the denominator 3 is nonzero. Live delivery on the triangle has numerator 0 and the one-held delivery has numerator -1, while the timestamps 0 and 1 on face (0, 1) differ and the denominator 5 is nonzero. The filled triangle of zero edges sums to 0 and the unfilled walk sums to 1. In sixths, the potential 0, 2, 11, 0 has differences -9, -2, 11, and 0, while 7 differs from 11 and 3 differs from 0. The empty carrier has length 0. These are finite identities in CognitiveWarfare.CochainBoundary. The three-window obstruction stays at DER-52.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `gradient_cancel`, `edge_double`, `potential_triangles`, `rewiring_cells`, `retained_change`, `delivery_numerators`, `closed_cycle`, `potential_sixths`, `empty_carrier`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/cochain_boundary_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_cochain_boundary.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10553_cochain_boundary.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10554` · Archive boundary residuals and graph-case count

- **Code**: `CW-M13-BOUNDARY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  There are 33867 pairs of a simple graph on at most 5 vertices and a vertex target, since 1 + 2 + 8 + 64 + 1024 + 32768 = 33867 and 2^(10+5) = 32768. The archive graph has 18 edges and 512 vertex masks. Its breadth-first order from vertex 0 is 0, 2, 1, 3, 4, 7, 8, 5, 6, with parents (1, 0, edge 1), (2, 0, edge 0), (3, 0, edge 2), (4, 0, edge 3), (5, 1, edge 5), (6, 1, edge 6), (7, 2, edge 7), and (8, 2, edge 8). For every mask below 512, the nearest residual equals the symmetric difference of the target and the selected boundary, and that residual is empty when the mask parity is even and is otherwise the singleton vertex 0. The three-edge star realizes the all-true 4-vertex target. Each of the three center choices leaves 2 mismatched rays. A loop and a repeated edge both evaluate to the zero boundary on 3 vertices. The target with vertices 1 and 2 set has residuals 0 and 2. These are finite identities in CognitiveWarfare.CochainBoundary. Bell checks stay at DER-200.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the boundary residuals.*
  - `DER-200` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the boundary residuals beside the Bell checks at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.CochainBoundary` (`fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: There are 33867 pairs of a simple graph on at most 5 vertices and a vertex target, since 1 + 2 + 8 + 64 + 1024 + 32768 = 33867 and 2^(10+5) = 32768. The archive graph has 18 edges and 512 vertex masks. Its breadth-first order from vertex 0 is 0, 2, 1, 3, 4, 7, 8, 5, 6, with parents (1, 0, edge 1), (2, 0, edge 0), (3, 0, edge 2), (4, 0, edge 3), (5, 1, edge 5), (6, 1, edge 6), (7, 2, edge 7), and (8, 2, edge 8). For every mask below 512, the nearest residual equals the symmetric difference of the target and the selected boundary, and that residual is empty when the mask parity is even and is otherwise the singleton vertex 0. The three-edge star realizes the all-true 4-vertex target. Each of the three center choices leaves 2 mismatched rays. A loop and a repeated edge both evaluate to the zero boundary on 3 vertices. The target with vertices 1 and 2 set has residuals 0 and 2. These are finite identities in CognitiveWarfare.CochainBoundary. Bell checks stay at DER-200.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `graph_cases`, `walk_shape`, `archive_residuals`, `star_boundary`, `star_clicks`, `loop_cancel`, `parallel_roots`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/cochain_boundary_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_cochain_boundary.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10553_cochain_boundary.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10555` · Support-overlap counts and the join certificate

- **Code**: `CW-M13-SUPPORT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Of the 4096 masks on three blocks of 4 bits, 3375 have every block nonzero, and 15 * 15 * 15 = 3375. On the three binary contexts whose rows are (0, 0) and (1, 1), closed by (0, 1) and (1, 0), the least overlap defect is 1 and no choice has defect 0. The pairs (0, 0) with (0, 0), (0, 0) with (0, 1), and (1, 0) with (0, 0) agree on the shared coordinate. Every singleton measurement-outcome on that cover is locally admitted, and none of the 8 full assignments is admitted. The four-context overlap count is 2. The consistent values are 1 at 300, 0 at 42, and 9 at 7, with those three keys distinct. The first child row that matches parent values 30 and 10 is index 1, the other row has 11 rather than 10, and the join assigns 7 measurements. One binary chain on measurements 0, 1, 2, and 3 has overlap defect 0, and 2^12 = 4096. These are finite identities in CognitiveWarfare.CochainBoundary. The contextual-fraction checks stay at DER-201.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the support-overlap counts.*
  - `DER-201` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the support-overlap counts beside the contextual-fraction checks at DER-201.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.CochainBoundary` (`fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Of the 4096 masks on three blocks of 4 bits, 3375 have every block nonzero, and 15 * 15 * 15 = 3375. On the three binary contexts whose rows are (0, 0) and (1, 1), closed by (0, 1) and (1, 0), the least overlap defect is 1 and no choice has defect 0. The pairs (0, 0) with (0, 0), (0, 0) with (0, 1), and (1, 0) with (0, 0) agree on the shared coordinate. Every singleton measurement-outcome on that cover is locally admitted, and none of the 8 full assignments is admitted. The four-context overlap count is 2. The consistent values are 1 at 300, 0 at 42, and 9 at 7, with those three keys distinct. The first child row that matches parent values 30 and 10 is index 1, the other row has 11 rather than 10, and the join assigns 7 measurements. One binary chain on measurements 0, 1, 2, and 3 has overlap defect 0, and 2^12 = 4096. These are finite identities in CognitiveWarfare.CochainBoundary. The contextual-fraction checks stay at DER-201.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `feasible_count`, `cycle_minimum`, `pair_agreements`, `local_admission`, `shared_mismatch`, `consistent_global`, `join_certificate`, `chain_global`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/cochain_boundary_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_cochain_boundary.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10553_cochain_boundary.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8028` · Named errors and the amplitude comparison stay unformalized

- **Code**: `CW-M13-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Named error enumerations, the exponential choice search, and the archived amplitude comparison are not finite Bool or Int identities in CognitiveWarfare.CochainBoundary. They stay owed. Coboundary numerals are DER-10553. Boundary residuals are DER-10554. Support-overlap numerals are DER-10555. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while the prose comparison is owed.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Named errors and the amplitude comparison stay owed beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Named error enumerations, the exponential choice search, and the archived amplitude comparison are not finite Bool or Int identities in CognitiveWarfare.CochainBoundary. They stay owed. Coboundary numerals are DER-10553. Boundary residuals are DER-10554. Support-overlap numerals are DER-10555. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10553_cochain_boundary.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10556` · Prefix-budget agreement and the last admitted state

- **Code**: `CW-M14-PREFIX` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For every budget, remaining, and charge below 8, the subtraction rejection test agrees with the sum test. The empty trace spends 0. The charges 0, 1, 0, and 1 on remainings 5, 4, 4, and 2, from budget 5, spend 2, and the accepted prefixes keep spent plus remaining at most 5. The step with remaining 4 and charge 2 from budget 5 is rejected by both tests. Overwriting from the pair (false, false) through the blocked pair stays at (false, false), and the word blocked, admitted, blocked ends at (true, false). An unsafe initial state 1 returns no state. The guarded case product 27 * 27 * 8 * 3 * 15 equals 262440. These are finite identities in CognitiveWarfare.GuardedQuery. The query budget stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the prefix-budget numerals.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the prefix-budget numerals beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.GuardedQuery` (`fm/lean/Aleph/0.2.4.2.0.GuardedQuery.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For every budget, remaining, and charge below 8, the subtraction rejection test agrees with the sum test. The empty trace spends 0. The charges 0, 1, 0, and 1 on remainings 5, 4, 4, and 2, from budget 5, spend 2, and the accepted prefixes keep spent plus remaining at most 5. The step with remaining 4 and charge 2 from budget 5 is rejected by both tests. Overwriting from the pair (false, false) through the blocked pair stays at (false, false), and the word blocked, admitted, blocked ends at (true, false). An unsafe initial state 1 returns no state. The guarded case product 27 * 27 * 8 * 3 * 15 equals 262440. These are finite identities in CognitiveWarfare.GuardedQuery. The query budget stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `reject_band`, `empty_trace`, `lift_trace`, `violating_step`, `guarded_blocked`, `guarded_admitted`, `guarded_invalid`, `case_product`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/guarded_query_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_guarded_query.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10556_guarded_query.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.2.0.GuardedQuery.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10557` · Query gap and correction-window ticks

- **Code**: `CW-M14-WINDOW` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The values 5 and -1 differ by 6. That gap is above tolerance 5 and not above tolerance 6, and -1 is at most 5. The pair agrees on a shared false answer and differs when the second answer is true. With growth 2 and initial bound 1, margin 14 on horizon 100 has last tick 6, margin 13 has last tick 5, horizon 5 has last tick 5, and margin 1 has no tick. Zero growth on horizon 0 has last tick 0. The durations 2 and 1 sum to 3, and 2 and 4 sum to 6. Then 1 + 2 * 3 = 7 and 1 + 2 * 6 = 13, with 7 and 13 below 14, while 13 is not below 13. These are finite identities in CognitiveWarfare.GuardedQuery. The depth-2 query fixture stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the query-gap numerals.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the query-gap numerals beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.GuardedQuery` (`fm/lean/Aleph/0.2.4.2.0.GuardedQuery.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The values 5 and -1 differ by 6. That gap is above tolerance 5 and not above tolerance 6, and -1 is at most 5. The pair agrees on a shared false answer and differs when the second answer is true. With growth 2 and initial bound 1, margin 14 on horizon 100 has last tick 6, margin 13 has last tick 5, horizon 5 has last tick 5, and margin 1 has no tick. Zero growth on horizon 0 has last tick 0. The durations 2 and 1 sum to 3, and 2 and 4 sum to 6. Then 1 + 2 * 3 = 7 and 1 + 2 * 6 = 13, with 7 and 13 below 14, while 13 is not below 13. These are finite identities in CognitiveWarfare.GuardedQuery. The depth-2 query fixture stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `obstruction_gap`, `permission_split`, `window_ticks`, `duration_sums`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/guarded_query_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_guarded_query.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10556_guarded_query.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.2.0.GuardedQuery.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10558` · Planner receipt, latency clip, and partition fixtures

- **Code**: `CW-M14-PLANNER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Plan actions 0 then 1 from state 0 spend 1 + 2 = 3 and stop at state 2 under budget 3. Budget 2, an unsafe successor, a missed goal, an unsupported action, an unsafe start, and action 9 each refuse. Recorded spend 0 does not equal 3. Clip of tick 3 by lag 5 yields 0. Skipping an incomplete tick yields no tick. Ticks 5 and 6 with lag 5 yield 0 and 1. The scaled profile pieces 44 - 40 and -1 - -2 are 4 and 1, and 4 + 1 = 5, which is below 40 and below 45. The cross identity 2 * 5 * 2 = 1 * 5 * 4 records the half cost. A zero factor gives cost 0. Unit distance matches the weight by 2 * 1 * 5 = 2 * 5 * 1. The identity partition is 0, 0, 1, 1. Adding the swap yields 0, 1, 2, 3. The two-action split yields 0, 1, 2, 3. Reports 3, 4, 3 with no update yield 0, 1, 0. The empty carrier stays empty. Two classes need one bit and four classes need two bits, since 1 < 2 = 2^1 and 2 < 4 = 2^2. A row of length 0 is not length 1, and index 1 is not strictly below 1. Intervention costs 2 + 4 = 6. Bound 9 is below 10, 10 is not below 10, and -1 is negative. Old evaluation of the first coordinate ignores the second. The standalone second coordinate evaluates to that bit, and a compound that still contains it does not. Sampled old questions ignore the second coordinate. Absolute gaps accept (0, 0) at tolerance 0, reject (0, 3) at tolerance 2, and accept (0, 3) at tolerance 4. Two copies of 2^200 sum to 2^201, and 2^201 - 1 is below 2^201. The empty observation list keeps both Boolean tables (false, true) and (true, false). Observation (false, true) keeps only (true, false). Retained weights 3 and 1 sit at index 1 of the lists 1, 3 and 3, 1. Target 0 accepts 0 and rejects the empty target. Duplicate answers on one mark collide, and one answer does not. Two of four width-2 tables set the high bit. Three equal roots have one distinct value. Across the sixteen presence masks, the all-present test and the always-false test are accepted and the always-true test is rejected. Tolerance -1 is negative and the empty pair list has length 0. On all 64 report-question pairs of width 3, a completing table exists exactly when the pairs do not collide. These are finite identities in CognitiveWarfare.GuardedQuery. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the planner and latency numerals.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the planner and latency numerals beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.GuardedQuery` (`fm/lean/Aleph/0.2.4.2.0.GuardedQuery.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Plan actions 0 then 1 from state 0 spend 1 + 2 = 3 and stop at state 2 under budget 3. Budget 2, an unsafe successor, a missed goal, an unsupported action, an unsafe start, and action 9 each refuse. Recorded spend 0 does not equal 3. Clip of tick 3 by lag 5 yields 0. Skipping an incomplete tick yields no tick. Ticks 5 and 6 with lag 5 yield 0 and 1. The scaled profile pieces 44 - 40 and -1 - -2 are 4 and 1, and 4 + 1 = 5, which is below 40 and below 45. The cross identity 2 * 5 * 2 = 1 * 5 * 4 records the half cost. A zero factor gives cost 0. Unit distance matches the weight by 2 * 1 * 5 = 2 * 5 * 1. The identity partition is 0, 0, 1, 1. Adding the swap yields 0, 1, 2, 3. The two-action split yields 0, 1, 2, 3. Reports 3, 4, 3 with no update yield 0, 1, 0. The empty carrier stays empty. Two classes need one bit and four classes need two bits, since 1 < 2 = 2^1 and 2 < 4 = 2^2. A row of length 0 is not length 1, and index 1 is not strictly below 1. Intervention costs 2 + 4 = 6. Bound 9 is below 10, 10 is not below 10, and -1 is negative. Old evaluation of the first coordinate ignores the second. The standalone second coordinate evaluates to that bit, and a compound that still contains it does not. Sampled old questions ignore the second coordinate. Absolute gaps accept (0, 0) at tolerance 0, reject (0, 3) at tolerance 2, and accept (0, 3) at tolerance 4. Two copies of 2^200 sum to 2^201, and 2^201 - 1 is below 2^201. The empty observation list keeps both Boolean tables (false, true) and (true, false). Observation (false, true) keeps only (true, false). Retained weights 3 and 1 sit at index 1 of the lists 1, 3 and 3, 1. Target 0 accepts 0 and rejects the empty target. Duplicate answers on one mark collide, and one answer does not. Two of four width-2 tables set the high bit. Three equal roots have one distinct value. Across the sixteen presence masks, the all-present test and the always-false test are accepted and the always-true test is rejected. Tolerance -1 is negative and the empty pair list has length 0. On all 64 report-question pairs of width 3, a completing table exists exactly when the pairs do not collide. These are finite identities in CognitiveWarfare.GuardedQuery. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (26)**: `plan_accepted`, `plan_refusals`, `forged_spent`, `clip_skip`, `profile_cost`, `partition_identity`, `partition_swap`, `partition_split`, `partition_reports`, `memory_bits`, `invalid_rows`, `intervention_bounds`, `old_first`, `expanded_second`, `sample_ignore`, `comparison_gaps`, `wide_gap`, `bridge_tables`, `retained_weight`, `transport_zero`, `mark_collision`, `high_bit_count`, `one_root`, `terminal_masks`, `negative_tolerance`, ... (26 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/guarded_query_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_guarded_query.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10556_guarded_query.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.2.0.GuardedQuery.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8029` · Process clock and the large searches stay unformalized

- **Code**: `CW-M14-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The process CPU clock, named refusal enumerations, the 65536-row partition search, the 262440-row guarded replay beyond the product 262440, the optimal query search beyond the recorded ticks, and the intervention search that returns initial error 7 are not finite Bool or Int identities in CognitiveWarfare.GuardedQuery. They stay owed. Prefix numerals are DER-10556. Query numerals are DER-10557. Planner and latency numerals are DER-10558. The query budget stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while the clock and the large searches are owed.*
  - `DER-152` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The process clock and the large searches stay owed beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The process CPU clock, named refusal enumerations, the 65536-row partition search, the 262440-row guarded replay beyond the product 262440, the optimal query search beyond the recorded ticks, and the intervention search that returns initial error 7 are not finite Bool or Int identities in CognitiveWarfare.GuardedQuery. They stay owed. Prefix numerals are DER-10556. Query numerals are DER-10557. Planner and latency numerals are DER-10558. The query budget stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10556_guarded_query.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10559` · Checked-archive append and recall numerals

- **Code**: `CW-M15-ARCHIVE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Equal labels with equal values keep the ordered concatenation of length 5 on labels 0, 1, and 2. Conflicting values 1 and 2 on label 0 are rejected in either side and across the join. Recall of label 0 at value 1 succeeds, and recall of 0 at 2, of 1 at 1, of a missing label, and of the empty archive fails. Across lengths 0, 1, and 2 and each code below 4 to that length, the conflict scan agrees with pairwise compatibility and recall agrees with the specification. The band size is 1 + 4 + 16 = 21. These are finite identities in CognitiveWarfare.ReportFibers. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the checked-archive numerals.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the archive numerals beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ReportFibers` (`fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Equal labels with equal values keep the ordered concatenation of length 5 on labels 0, 1, and 2. Conflicting values 1 and 2 on label 0 are rejected in either side and across the join. Recall of label 0 at value 1 succeeds, and recall of 0 at 2, of 1 at 1, of a missing label, and of the empty archive fails. Across lengths 0, 1, and 2 and each code below 4 to that length, the conflict scan agrees with pairwise compatibility and recall agrees with the specification. The band size is 1 + 4 + 16 = 21. These are finite identities in CognitiveWarfare.ReportFibers. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `archive_keep`, `archive_conflict`, `recall_local`, `archive_band`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/report_fibers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_report_fibers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10559_report_fibers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10560` · Shifted fibre midpoint and small fibre width

- **Code**: `CW-M15-MIDPOINT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With base equal to the negation of 2^150, the values base plus 112 and base plus 143 differ by 31 and sum to 2 times base plus 255. On rows (0, 1), (0, 4), and (1, 8), the width is 3 and the twice-midpoints are 5 and 16. The empty row list has width 0 and no midpoint. A witness that pairs different labels fails the same-label test, and 4 minus 1 equals 3, which is not 4. Across counts 0 through 4 and each base-6 code, the fibre radius equals the same-label gap. The band size is 1 + 6 + 36 + 216 + 1296 = 1555. These are finite identities in CognitiveWarfare.ReportFibers. The unshifted width-31 midpoint stays at DER-219.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the shifted fibre numerals.*
  - `DER-219` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the shifted midpoint beside the unshifted width at DER-219.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ReportFibers` (`fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: With base equal to the negation of 2^150, the values base plus 112 and base plus 143 differ by 31 and sum to 2 times base plus 255. On rows (0, 1), (0, 4), and (1, 8), the width is 3 and the twice-midpoints are 5 and 16. The empty row list has width 0 and no midpoint. A witness that pairs different labels fails the same-label test, and 4 minus 1 equals 3, which is not 4. Across counts 0 through 4 and each base-6 code, the fibre radius equals the same-label gap. The band size is 1 + 6 + 36 + 216 + 1296 = 1555. These are finite identities in CognitiveWarfare.ReportFibers. The unshifted width-31 midpoint stays at DER-219.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `shifted_midpoint`, `small_fiber_width`, `forged_witness`, `fiber_band`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/report_fibers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_report_fibers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10559_report_fibers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10561` · Joint stop, memory contract, and distinguishing words

- **Code**: `CW-M15-STOP` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For each width and height from 1 through 6, the first width times height mixed-radix pairs do not stop, and the next pair repeats the first pair. The rectangle count is 6 * 6 = 36. The list with pairs (0, 0, false), (0, 0, false), (0, 0, true) stops as a repeat of the first pair, and a refusal reading of that list does not match the scan. A repeat whose first index is not strictly earlier fails. The empty list is clear. The pair that leaves the carrier 0, 1 is outside at the later tick. On the left carrier 0, the tied pair is a refusal, not a repeat. The reversed encode 0, 2, 1, 3 with reports false, false, true, true matches both the identity memory and the reversed memory. The first-bit encode 0, 0, 1, 1 with memory rows 0, 1 and 0, 1 mismatches at the second state. A short list fails the shape test, and the empty list passes. Across the 4^5 = 1024 two-state tables, the contract agrees with the four-step prefix. The later action separates states 0 and 1 on reports 0, 0, 0, 1, and the earlier action does not. The other update needs the word 1 then 0. Reports 0, 1 with no update separate on the empty word. Reports 0, 0 with the swap update stay unseparated. A row that leaves the state set is invalid, and a one-state row whose entry is 1 is invalid. Reports 0, 0, 1 with update 1, 2, 2 collide, and the empty domain does not. The search sizes 8 * 27 * 27 = 5832, 4^5 * 32 = 32768, 2^9 = 512, and 3^4 = 81 are recorded numerals. These are finite identities in CognitiveWarfare.ReportFibers. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the stop, memory, and word numerals.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the stop and memory numerals beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ReportFibers` (`fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For each width and height from 1 through 6, the first width times height mixed-radix pairs do not stop, and the next pair repeats the first pair. The rectangle count is 6 * 6 = 36. The list with pairs (0, 0, false), (0, 0, false), (0, 0, true) stops as a repeat of the first pair, and a refusal reading of that list does not match the scan. A repeat whose first index is not strictly earlier fails. The empty list is clear. The pair that leaves the carrier 0, 1 is outside at the later tick. On the left carrier 0, the tied pair is a refusal, not a repeat. The reversed encode 0, 2, 1, 3 with reports false, false, true, true matches both the identity memory and the reversed memory. The first-bit encode 0, 0, 1, 1 with memory rows 0, 1 and 0, 1 mismatches at the second state. A short list fails the shape test, and the empty list passes. Across the 4^5 = 1024 two-state tables, the contract agrees with the four-step prefix. The later action separates states 0 and 1 on reports 0, 0, 0, 1, and the earlier action does not. The other update needs the word 1 then 0. Reports 0, 1 with no update separate on the empty word. Reports 0, 0 with the swap update stay unseparated. A row that leaves the state set is invalid, and a one-state row whose entry is 1 is invalid. Reports 0, 0, 1 with update 1, 2, 2 collide, and the empty domain does not. The search sizes 8 * 27 * 27 = 5832, 4^5 * 32 = 32768, 2^9 = 512, and 3^4 = 81 are recorded numerals. These are finite identities in CognitiveWarfare.ReportFibers. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `product_ceiling`, `forged_stops`, `memory_reverse_ok`, `memory_swap_mismatch`, `memory_shape`, `two_state_band`, `short_later_action`, `word_order`, `empty_word_and_cycle`, `invalid_rows`, `fiber_collision`, `search_numerals`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/report_fibers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_report_fibers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10559_report_fibers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10562` · Ranking, hold sync, and grounded order

- **Code**: `CW-M15-RANK` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On the six states, the longest-path ranks are 0, 0, 1, 2, 3, 0. The pairs 0 to 1, 1 to 2, and 2 to 0 are present, and the opposite edges are absent. Trace 0, 1, 0 collides at the first and third positions, and position 100 is absent. For each count from 1 through 8 and each hold from 0 through 6, one fewer than count windows stay open and the next window refuses. The band size is 8 * 7 = 56. The window 2, 1, 2 with hold 2 refuses at the first attempt, with an increase and without stability. The windows 1 and then 2, 2 stay open. An empty window is invalid. Hold 0 on 1, 1 is invalid. Report 3 is unknown. Mixed steps with one budget and two free admissions stay open, the same steps with one free admission stop for a budget reason, a zero budget stops at the first step, and a large budget stays open. Across counts, budgets, and free counts below 6, the capped prefix stays open and the next step stops at the cap. The band size is 216. Across counts 1 through 8 and initial budgets 0 through 8, the charged prefix stays open and the next charged step is a joint refusal. The band size is 8 * 9 = 72. A charged step from budget 0 stops for a budget reason. Report 2 lies outside a local order of size 2. The grounded rows on reports 0, 1, 0 are irreflexive, the two rows for report 0 agree, and the relation is transitive on 0, 1, 2. Report 1 ranks above 0, and report 0 does not rank above 1. These are finite identities in CognitiveWarfare.ReportFibers. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the ranking numerals.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the ranking numerals beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ReportFibers` (`fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On the six states, the longest-path ranks are 0, 0, 1, 2, 3, 0. The pairs 0 to 1, 1 to 2, and 2 to 0 are present, and the opposite edges are absent. Trace 0, 1, 0 collides at the first and third positions, and position 100 is absent. For each count from 1 through 8 and each hold from 0 through 6, one fewer than count windows stay open and the next window refuses. The band size is 8 * 7 = 56. The window 2, 1, 2 with hold 2 refuses at the first attempt, with an increase and without stability. The windows 1 and then 2, 2 stay open. An empty window is invalid. Hold 0 on 1, 1 is invalid. Report 3 is unknown. Mixed steps with one budget and two free admissions stay open, the same steps with one free admission stop for a budget reason, a zero budget stops at the first step, and a large budget stays open. Across counts, budgets, and free counts below 6, the capped prefix stays open and the next step stops at the cap. The band size is 216. Across counts 1 through 8 and initial budgets 0 through 8, the charged prefix stays open and the next charged step is a joint refusal. The band size is 8 * 9 = 72. A charged step from budget 0 stops for a budget reason. Report 2 lies outside a local order of size 2. The grounded rows on reports 0, 1, 0 are irreflexive, the two rows for report 0 agree, and the relation is transitive on 0, 1, 2. Report 1 ranks above 0, and report 0 does not rank above 1. These are finite identities in CognitiveWarfare.ReportFibers. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `longest_ranks`, `pair_and_cycle`, `trace_collision`, `serial_deadline`, `hold_cases`, `mixed_band`, `mixed_examples`, `admission_bound`, `admission_split`, `grounded_order`, `repeat_step`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/report_fibers_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_report_fibers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10559_report_fibers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.4.0.ReportFibers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8030` · Large searches and named error lists stay unformalized

- **Code**: `CW-M15-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Archive lengths 3 through 5, the five-tick scan of size 32768, the three-state word search of size 5832, the 512-mask shared graph, rank traces beyond the six-state fixture, overflow at the largest machine word, fibres other than the one shifted fixture, and named error enumerations are not finite Bool or Int identities in CognitiveWarfare.ReportFibers. They stay owed. Archive numerals are DER-10559. Fibre numerals are DER-10560. Stop, memory, and word numerals are DER-10561. Ranking numerals are DER-10562. The unshifted width-31 midpoint stays at DER-219. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while the large searches are owed.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The large searches stay owed beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Archive lengths 3 through 5, the five-tick scan of size 32768, the three-state word search of size 5832, the 512-mask shared graph, rank traces beyond the six-state fixture, overflow at the largest machine word, fibres other than the one shifted fixture, and named error enumerations are not finite Bool or Int identities in CognitiveWarfare.ReportFibers. They stay owed. Archive numerals are DER-10559. Fibre numerals are DER-10560. Stop, memory, and word numerals are DER-10561. Ranking numerals are DER-10562. The unshifted width-31 midpoint stays at DER-219. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10559_report_fibers.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10563` · Card deletion runs on 511 bit inputs

- **Code**: `CW-M16-CARD` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For each length from 0 through 8 and each bit word of that length, the programs 1, 1, 0 and 1, 0 and 0 remove the first 1 of the input and spend the program length. The inputs checked number 1 + 2 + 4 + ... + 2^8 = 511. On the adopted trace, program 1, 1, 0 on input 1, 1, 0 returns 1, 0 at cost 3, program 1, 0 on 1, 0 returns 0 at cost 2, and program 0 on 0 returns 0 at cost 1. A program without 0 returns its input and spends its length: 1, 1 on 1, 0, 1 returns 1, 0, 1 at cost 2, and the empty program on the empty input costs 0. Program 0, 1 on 1, 1 returns 1 at cost 1. These are finite identities in CognitiveWarfare.SyntheticTrials. The relational no-go stays at DER-154.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the card deletion runs on 511 bit inputs.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the card-deletion numerals beside the relational no-go at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.SyntheticTrials` (`fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For each length from 0 through 8 and each bit word of that length, the programs 1, 1, 0 and 1, 0 and 0 remove the first 1 of the input and spend the program length. The inputs checked number 1 + 2 + 4 + ... + 2^8 = 511. On the adopted trace, program 1, 1, 0 on input 1, 1, 0 returns 1, 0 at cost 3, program 1, 0 on 1, 0 returns 0 at cost 2, and program 0 on 0 returns 0 at cost 1. A program without 0 returns its input and spends its length: 1, 1 on 1, 0, 1 returns 1, 0, 1 at cost 2, and the empty program on the empty input costs 0. Program 0, 1 on 1, 1 returns 1 at cost 1. These are finite identities in CognitiveWarfare.SyntheticTrials. The relational no-go stays at DER-154.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `card_band`, `adopted_trace`, `delete_placement`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/synthetic_trials_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_synthetic_trials.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10563_synthetic_trials.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10564` · Fibre action criterion on 585 small cases

- **Code**: `CW-M16-FIBRE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For 0 through 3 states, each two-valued report labelling, and each table of allowed actions with two actions per state, every report fibre has a common allowed action exactly when some policy that reads only the report picks an allowed action in every state. The cases number 1 + 2 * 4 + 4 * 16 + 8 * 64 = 585. On two states with one report, the allowed table 9 has neither and the table 5 has both. With the reports split by labelling 2, the table 9 has both. These are finite identities in CognitiveWarfare.SyntheticTrials. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the fibre action criterion on 585 small cases.*
  - `DER-117` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the fibre-action numerals beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.SyntheticTrials` (`fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For 0 through 3 states, each two-valued report labelling, and each table of allowed actions with two actions per state, every report fibre has a common allowed action exactly when some policy that reads only the report picks an allowed action in every state. The cases number 1 + 2 * 4 + 4 * 16 + 8 * 64 = 585. On two states with one report, the allowed table 9 has neither and the table 5 has both. With the reports split by labelling 2, the table 9 has both. These are finite identities in CognitiveWarfare.SyntheticTrials. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `fiber_band`, `fiber_examples`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/synthetic_trials_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_synthetic_trials.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10563_synthetic_trials.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10565` · Query closure, clean capacity, and design rows

- **Code**: `CW-M16-QUERY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On three hidden bits with the seven parity queries of masks 4, 2, 1, 6, 5, 3, and 7, for each observed mask and each true world, a query is constant on the worlds that agree with the truth on the observed bits exactly when the query reads only observed bits. The known-query counts are 0, 1, 3, 7, and 3 for the observed masks 0, 4, 6, 7, and 3. In the clean schedule over rounds 0 through 9 the counts are 1, 3, and then 7. In the correspondence schedule, which drops the first bit in rounds 5 and 6, the counts are 3 in rounds 5 and 6, 7 in rounds 4 and 7, and 1 in round 0. The design numerals 8 * 5 * 3 * 3 = 360 and 5 * 3 = 15 are recorded. These are finite identities in CognitiveWarfare.SyntheticTrials. Contextual checks stay at DER-201.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the query closure, clean capacity, and design rows.*
  - `DER-201` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the query-closure numerals beside the contextual checks at DER-201.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.SyntheticTrials` (`fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On three hidden bits with the seven parity queries of masks 4, 2, 1, 6, 5, 3, and 7, for each observed mask and each true world, a query is constant on the worlds that agree with the truth on the observed bits exactly when the query reads only observed bits. The known-query counts are 0, 1, 3, 7, and 3 for the observed masks 0, 4, 6, 7, and 3. In the clean schedule over rounds 0 through 9 the counts are 1, 3, and then 7. In the correspondence schedule, which drops the first bit in rounds 5 and 6, the counts are 3 in rounds 5 and 6, 7 in rounds 4 and 7, and 1 in round 0. The design numerals 8 * 5 * 3 * 3 = 360 and 5 * 3 = 15 are recorded. These are finite identities in CognitiveWarfare.SyntheticTrials. Contextual checks stay at DER-201.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `closure_band`, `known_counts`, `clean_caps`, `correspondence_rounds`, `design_rows`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/synthetic_trials_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_synthetic_trials.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10563_synthetic_trials.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10566` · Reserve pairs, method rotation, and order balance

- **Code**: `CW-M16-RESERVE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Over the 121 splits a + b = 100 with a from 0 through 120, the reserve b is nonnegative in 101 splits and negative in 20. Exactly one split has b = 20, at a = 80, and exactly one has b = -20, at a = 120. No split has both. The scan opens at a limit of 121 and not at 120. In each of the blocks 0 through 7, the methods at offsets 0, 1, and 2 are distinct, and blocks 0 and 1 start with methods 0 and 1. Over the six orders of three methods, each method stands at each position twice. The numerals 4 * 6 * 3 = 72, b = 100 at a = 0, b = 0 at a = 100, and b = -1 at a = 101 are recorded. These are finite identities in CognitiveWarfare.SyntheticTrials. Institutional reading stays at DER-209.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the reserve pairs, method rotation, and order balance.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the reserve-pair numerals beside the institutional reading at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.SyntheticTrials` (`fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Over the 121 splits a + b = 100 with a from 0 through 120, the reserve b is nonnegative in 101 splits and negative in 20. Exactly one split has b = 20, at a = 80, and exactly one has b = -20, at a = 120. No split has both. The scan opens at a limit of 121 and not at 120. In each of the blocks 0 through 7, the methods at offsets 0, 1, and 2 are distinct, and blocks 0 and 1 start with methods 0 and 1. Over the six orders of three methods, each method stands at each position twice. The numerals 4 * 6 * 3 = 72, b = 100 at a = 0, b = 0 at a = 100, and b = -1 at a = 101 are recorded. These are finite identities in CognitiveWarfare.SyntheticTrials. Institutional reading stays at DER-209.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `method_rotation`, `reserve_counts`, `total_sum`, `budget_gate`, `econ_positions`, `econ_cells`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/synthetic_trials_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_synthetic_trials.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10563_synthetic_trials.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10567` · Growth-word census and the ranking grid

- **Code**: `CW-M16-GROWTH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Restricted growth words of lengths 2, 3, and 4 number 2, 5, and 15. For every pair of such words of one length, refinement agrees with the existence of a consistent label translation. The pairs number 4 + 25 + 225 = 254. Refinement is unchanged when both words are relabelled by any of the 2, 6, and 24 permutations of their positions. The words 0, 0, 1 and 0, 1, 1 fail refinement in that order and have no translation. In the ranking grid of budgets 0, 2, 4, 8, and 16 with three methods and three repetitions, which has 5 * 3 * 3 = 45 cells, each method takes 3 of the 9 rotation slots. These are finite identities in CognitiveWarfare.SyntheticTrials. The relational no-go stays at DER-154.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the growth-word census and the ranking grid.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the growth-word census beside the relational no-go at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.SyntheticTrials` (`fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Restricted growth words of lengths 2, 3, and 4 number 2, 5, and 15. For every pair of such words of one length, refinement agrees with the existence of a consistent label translation. The pairs number 4 + 25 + 225 = 254. Refinement is unchanged when both words are relabelled by any of the 2, 6, and 24 permutations of their positions. The words 0, 0, 1 and 0, 1, 1 fail refinement in that order and have no translation. In the ranking grid of budgets 0, 2, 4, 8, and 16 with three methods and three repetitions, which has 5 * 3 * 3 = 45 cells, each method takes 3 of the 9 rotation slots. These are finite identities in CognitiveWarfare.SyntheticTrials. The relational no-go stays at DER-154.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `partition_lengths`, `factor_band`, `relabel_band`, `join_example`, `rank_grid`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/synthetic_trials_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_synthetic_trials.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10563_synthetic_trials.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8031` · Seeded labels, sealed hashes, and host clocks stay unformalized

- **Code**: `CW-M16-PROSE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Seeded labels, sealed hashes, frozen rows, host clocks, actor names, and topic prose of the synthetic trials and the repository audit are not finite Bool or Nat identities in CognitiveWarfare.SyntheticTrials. They stay owed. Card numerals are DER-10563. Fibre numerals are DER-10564. Query numerals are DER-10565. Reserve and order numerals are DER-10566. Growth-word and ranking numerals are DER-10567. The fibre criterion stays at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The trial labels and host records stay owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: Seeded labels, sealed hashes, frozen rows, host clocks, actor names, and topic prose of the synthetic trials and the repository audit are not finite Bool or Nat identities in CognitiveWarfare.SyntheticTrials. They stay owed. Card numerals are DER-10563. Fibre numerals are DER-10564. Query numerals are DER-10565. Reserve and order numerals are DER-10566. Growth-word and ranking numerals are DER-10567. The fibre criterion stays at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10563_synthetic_trials.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10568` · Pinned unit catalogue: 8526 groups partition 27073 listed member IDs

- **Code**: `CW-M17-CATALOGUE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  code/rust/cognitive_warfare/tests/unit_catalogue.rs reads the pinned dag/derivations/cw_migration/source/derivation_unit_catalogue.json and checks its bytes, header marginals, 8526 nonempty groups, 27073 distinct member IDs, prefix counts, standalone ID rule, 259 one-member source groups, and zero graph_links on every row. CognitiveWarfare.Source.UnitCatalogue checks the corresponding numeral identities and conditional row-partition statements; a triage label supplies neither proof nor endorsement. The member count is 36 below the 27109 review numeral in the DER-10535 atlas-spine series (ledger arithmetic at DER-10538). This is a count comparison, not an ID match, and no spine numeral changes.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10535` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied catalogue stays owed beside the atlas spine numerals at DER-10535.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.UnitCatalogue` (`fm/lean/ProofChecks/CognitiveWarfare/Source/UnitCatalogue.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: code/rust/cognitive_warfare/tests/unit_catalogue.rs reads the pinned dag/derivations/cw_migration/source/derivation_unit_catalogue.json and checks its bytes, header marginals, 8526 nonempty groups, 27073 distinct member IDs, prefix counts, standalone ID rule, 259 one-member source groups, and zero graph_links on every row. CognitiveWarfare.Source.UnitCatalogue checks the corresponding numeral identities and conditional row-partition statements; a triage label supplies neither proof nor endorsement. The member count is 36 below the 27109 review numeral in the DER-10535 atlas-spine series (ledger arithmetic at DER-10538). This is a count comparison, not an ID match, and no spine numeral changes.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `class_total`, `kind_total`, `prefix_total`, `snapshot_gap`, `split_lengths`, `split_membership`, `kind_partition`, `standalone_shape`, `singleton_source_ok`, `singleton_counterexample`, `split_all_left`, `graph_partition_iff`, `graph_partition_nonempty`, `graph_counts_at_pin`, `triage_ignores_flags`, `triage_not_evidence`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/unit_catalogue_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/unit_catalogue.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/source/derivation_unit_catalogue.json`, `dag/derivations/cw_migration/der_10568_unit_catalogue.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/Source/UnitCatalogue.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10569` · M18 fixture custody, count identities, and replay boundaries

- **Code**: `CW-M18-FIXTURES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  CognitiveWarfare.Source.ObserverEditionFixtures checks the Bell receipt partition (18 choice-free rows and 2 choice-bearing rows), live/omitted mismatch additivity and a counterexample to live-only coverage, the four-finalist total of 53, the 11-case comparison tallies, a mixed total-100 reserve fibre, and the separation of restoration custody from rerun evidence. code/rust/cognitive_warfare/tests/observer_edition_fixtures.rs pins all 17 listed M18 files by byte length and SHA-256 and checks selected fields, case and ticket relations, recounted verdict/action metrics, the request-to-receipt digest, and the PR51 custody fields. The test does not execute the archived replays or inspect the 208 referenced Git objects. The Python-to-Rust replay ports for Bell next-20 and papers 009-011 remain at OWE-8033. The fibre criterion remains at DER-117.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied fixtures stay owed beside the fibre criterion at DER-117.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ObserverEditionFixtures` (`fm/lean/Aleph/0.8.5.2.0.SourceObserverEditionFixtures.lean`) and Rust implementation `code/rust/cognitive_warfare/archived_lean.rs`, `code/rust/cognitive_warfare/bin/replay_bell_neg_mass_next20.rs`, `code/rust/cognitive_warfare/bin/replay_observer_context.rs`, `code/rust/cognitive_warfare/bin/replay_papers_009_011.rs`, `code/rust/cognitive_warfare/finite_decisions.rs`, `code/rust/cognitive_warfare/finite_decisions/canonical_json.rs`, `code/rust/cognitive_warfare/finite_decisions/oracle.rs`, `code/rust/cognitive_warfare/finite_decisions/replay.rs`, `code/rust/cognitive_warfare/papers_009_011.rs`, `code/rust/cognitive_warfare/assertion_audit.rs`, `code/rust/cognitive_warfare/blind_source.rs`, `code/rust/cognitive_warfare/epistemic_witnesses.rs`, `code/rust/cognitive_warfare/institution.rs`, `code/rust/cognitive_warfare/institutional_correction.rs`, `code/rust/cognitive_warfare/py.rs`, `code/rust/cognitive_warfare/situated_inquiry.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: CognitiveWarfare.Source.ObserverEditionFixtures checks the Bell receipt partition (18 choice-free rows and 2 choice-bearing rows), live/omitted mismatch additivity and a counterexample to live-only coverage, the four-finalist total of 53, the 11-case comparison tallies, a mixed total-100 reserve fibre, and the separation of restoration custody from rerun evidence. code/rust/cognitive_warfare/tests/observer_edition_fixtures.rs pins all 17 listed M18 files by byte length and SHA-256 and checks selected fields, case and ticket relations, recounted verdict/action metrics, the request-to-receipt digest, and the PR51 custody fields. The test does not execute the archived replays or inspect the 208 referenced Git objects. The Python-to-Rust replay ports for Bell next-20 and papers 009-011 remain at OWE-8033. The fibre criterion remains at DER-117.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `bell_partition`, `mismatch_append`, `omitted_mismatch`, `finalist_total`, `edition_boundary`, `tally_denominators`, `tally_scores`, `reserve_collision`, `reserve_nonempty`, `restoration_fields`, `custody_does_not_entail_rerun`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/observer_edition_fixtures_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/observer_edition_fixtures.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10569_observer_edition_fixtures.md`, `dag/derivations/cw_migration/source/institutional_decisions/fixtures/institution.json`, `dag/derivations/cw_migration/source/presentation_evaluation/fixtures/presentations.json`, `dag/derivations/cw_migration/source/proof_knowledge_obligations/README.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.2.0.SourceObserverEditionFixtures.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10570` · M19 report-memory notes: 26 copy bindings and a finite comparison horizon

- **Code**: `CW-M19-READMES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  code/rust/src/cognitive_warfare/tests/m19_report_memory_notes.rs reads all 26 copied M19 READMEs under dag/derivations/cw_migration/source/ and checks their byte lengths, SHA-256 digests, nonempty headings, exact Lean/Rust/test link bindings (10 distinct Lean modules, 11 Rust source files, and 14 cited Rust test targets), and ported target paths. CognitiveWarfare.Source.ReportMemoryHorizonNotes checks the three row partitions, the strict grounded comparison bound with failure at a source tick k<N for N+1 covered observations, both A,B,A order fixtures, binary closed-walk parity for two and three edges, and the distinction between citing a test and reading a note. The 14 historical targets passed their finite cases on 2026-11-17 without reading the notes. Existing module registrations remain at DER-10575, DER-10576, DER-10579, DER-10589, DER-10591, DER-10592, DER-10594, DER-10595, DER-10596, and DER-10597. Report-only acceptance stays at DER-153.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10559` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied notes stay owed beside the checked-archive numerals at DER-10559.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReportMemoryHorizonNotes` (`fm/lean/CognitiveWarfare/Source/ReportMemoryHorizonNotes.lean`) and Rust implementation `code/rust/src/cognitive_warfare/src/adaptive_queries.rs`, `code/rust/src/cognitive_warfare/src/checked_archive.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/compression.rs`, `code/rust/src/cognitive_warfare/src/intervention_planning.rs`, `code/rust/src/cognitive_warfare/src/joint_report_stopping.rs`, `code/rust/src/cognitive_warfare/src/latency_endpoints.rs`, `code/rust/src/cognitive_warfare/src/memory_updates.rs`, `code/rust/src/cognitive_warfare/src/minimum_rsi.rs`, `code/rust/src/cognitive_warfare/src/report_fibers.rs`, `code/rust/src/cognitive_warfare/src/report_grounded_ranking.rs`, `code/rust/src/cognitive_warfare/src/shared_report_ranking.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: code/rust/src/cognitive_warfare/tests/m19_report_memory_notes.rs reads all 26 copied M19 READMEs under dag/derivations/cw_migration/source/ and checks their byte lengths, SHA-256 digests, nonempty headings, exact Lean/Rust/test link bindings (10 distinct Lean modules, 11 Rust source files, and 14 cited Rust test targets), and ported target paths. CognitiveWarfare.Source.ReportMemoryHorizonNotes checks the three row partitions, the strict grounded comparison bound with failure at a source tick k<N for N+1 covered observations, both A,B,A order fixtures, binary closed-walk parity for two and three edges, and the distinction between citing a test and reading a note. The 14 historical targets passed their finite cases on 2026-11-17 without reading the notes. Existing module registrations remain at DER-10575, DER-10576, DER-10579, DER-10589, DER-10591, DER-10592, DER-10594, DER-10595, DER-10596, and DER-10597. Report-only acceptance stays at DER-153.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (20)**: `note_count`, `lean_partition`, `src_partition`, `test_partition`, `scan`, `remove_slot`, `pigeonhole`, `compose_prefix`, `repeat_blocks`, `finite_horizon`, `first_by_repeat`, `first_in_cover`, `n_plus_one_steps`, `aba_before`, `aba_at`, `closed_two`, `closed_three`, `all_mismatch_triangle`, `note_reference_not_check`, `citation_does_not_entail_read`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/report_memory_horizon_notes_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m19_report_memory_notes.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10570_report_memory_horizon_notes.md`, `dag/derivations/cw_migration/source/binary_comparison_parity/README.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.10.0.SourceReportMemoryHorizonNotes.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10571` · M20 query and intervention notes: 18 file bindings and finite planning bounds

- **Code**: `CW-M20-READMES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  code/rust/src/cognitive_warfare/tests/m20_query_intervention_notes.rs reads all 18 copied M20 READMEs under dag/derivations/cw_migration/source/ and checks their byte lengths, SHA-256 digests, nonempty headings, exact archived destination links across six Lean modules, six Rust source files, and six Rust test targets (11, 2, 2, 1, 1, and 1 note bindings), ported target existence, and the planner results.json sibling, with byte-corruption, truncation, and per-role link controls. CognitiveWarfare.Source.QueryInterventionNotes checks the 18-note partition, separation between citation and note reading, finite-prefix budget bounds, guarded-word safety and transactional rollback, strict open-margin deadlines and enclosure thresholds, query indistinguishability obstruction, and closed-set intervention refusal across every finite horizon. The six cited historical targets passed 65 fixture cases on 2026-11-17 without reading the notes. Existing module registrations remain at DER-10575, DER-10588, DER-10590, DER-10591, DER-10594, and DER-10595. The adaptive query budget stays at DER-152.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10556` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied notes stay owed beside the prefix-budget numerals at DER-10556.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.QueryInterventionNotes` (`fm/lean/CognitiveWarfare/Source/QueryInterventionNotes.lean`) and Rust implementation `code/rust/src/cognitive_warfare/src/adaptive_queries.rs`, `code/rust/src/cognitive_warfare/src/certified_guarded_transition_planner.rs`, `code/rust/src/cognitive_warfare/src/guarded_updates.rs`, `code/rust/src/cognitive_warfare/src/intervention_planning.rs`, `code/rust/src/cognitive_warfare/src/latency_endpoints.rs`, `code/rust/src/cognitive_warfare/src/prefix_budget.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: code/rust/src/cognitive_warfare/tests/m20_query_intervention_notes.rs reads all 18 copied M20 READMEs under dag/derivations/cw_migration/source/ and checks their byte lengths, SHA-256 digests, nonempty headings, exact archived destination links across six Lean modules, six Rust source files, and six Rust test targets (11, 2, 2, 1, 1, and 1 note bindings), ported target existence, and the planner results.json sibling, with byte-corruption, truncation, and per-role link controls. CognitiveWarfare.Source.QueryInterventionNotes checks the 18-note partition, separation between citation and note reading, finite-prefix budget bounds, guarded-word safety and transactional rollback, strict open-margin deadlines and enclosure thresholds, query indistinguishability obstruction, and closed-set intervention refusal across every finite horizon. The six cited historical targets passed 65 fixture cases on 2026-11-17 without reading the notes. Existing module registrations remain at DER-10575, DER-10588, DER-10590, DER-10591, DER-10594, and DER-10595. The adaptive query budget stays at DER-152.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (20)**: `binding_inventory`, `every_note_listed`, `every_family_listed`, `target_partitions`, `historical_cases_not_bindings`, `finite_prefix_bound`, `step_refused`, `step_safe`, `run_guarded_safe`, `preview_append`, `transaction_refusal`, `refusal_after_successful_prefix`, `strict_open_margin_deadline`, `enclosure_threshold`, `same_prediction`, `query_obstruction`, `closed_refusal`, `lift_feasible`, `note_reference_not_check`, `note_read_and_matched`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/query_intervention_notes_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m20_query_intervention_notes.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10571_query_intervention_notes.md`, `dag/derivations/cw_migration/source/action_dependent_query_planning/README.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.4.0.SourceQueryInterventionNotes.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10572` · M21 deficiency and recovery notes: 35 file bindings and finite integer certificates

- **Code**: `CW-M21-READMES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  code/rust/src/cognitive_warfare/tests/m21_deficiency_recovery_notes.rs reads all 35 copied M21 README files under dag/derivations/cw_migration/source/ and checks byte lengths, SHA-256 digests, nonempty headings, exact link multisets (34 references to BoundedLoss.lean ported at DER-10576, 1 reference to WeightedProfileDefect.lean absent from the port directory and owed at OWE-8032, 36 Rust source link occurrences across 8 files because prior_weighted_deficiency links both deficiency_lp.rs and deficiency_lp/decision.rs, and 35 test links across 11 files), port file presence/absence, and byte-corruption, truncation, and link-tampering controls. CognitiveWarfare.Source.DeficiencyRecoveryNotes checks the manifest partition, note-reading separation, balanced mass, sharp bounded-loss transfer, primal and dual slacks, scaled weak duality and zero-gap optimality, supplied-kernel composition, and weighted indicator positivity across 39 theorems. The 99 historical test cases recorded on 2026-11-17 exercised the modules without reading the notes. BoundedLoss stays at DER-10576 and WeightedProfileDefect stays at OWE-8032.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10545` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied notes stay owed beside the deficiency numerals at DER-10545.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.DeficiencyRecoveryNotes` (`fm/lean/CognitiveWarfare/Source/DeficiencyRecoveryNotes.lean`) and Rust implementation `code/rust/src/cognitive_warfare/src/bounded_loss.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/compression.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/decision.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/least_favorable.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/simplex.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/support_erasure.rs`, `code/rust/src/cognitive_warfare/src/latency_endpoints.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: code/rust/src/cognitive_warfare/tests/m21_deficiency_recovery_notes.rs reads all 35 copied M21 README files under dag/derivations/cw_migration/source/ and checks byte lengths, SHA-256 digests, nonempty headings, exact link multisets (34 references to BoundedLoss.lean ported at DER-10576, 1 reference to WeightedProfileDefect.lean absent from the port directory and owed at OWE-8032, 36 Rust source link occurrences across 8 files because prior_weighted_deficiency links both deficiency_lp.rs and deficiency_lp/decision.rs, and 35 test links across 11 files), port file presence/absence, and byte-corruption, truncation, and link-tampering controls. CognitiveWarfare.Source.DeficiencyRecoveryNotes checks the manifest partition, note-reading separation, balanced mass, sharp bounded-loss transfer, primal and dual slacks, scaled weak duality and zero-gap optimality, supplied-kernel composition, and weighted indicator positivity across 39 theorems. The 99 historical test cases recorded on 2026-11-17 exercised the modules without reading the notes. BoundedLoss stays at DER-10576 and WeightedProfileDefect stays at OWE-8032.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (39)**: `lean_partition`, `source_partition`, `test_partition`, `note_reference_not_check`, `sCongr`, `sMono`, `sZero`, `sNonneg`, `sAdd`, `sSub`, `sR`, `sL`, `sSwap`, `sPos`, `sZeroIff`, `split_mass`, `balanced_mass`, `loss_upper`, `bounded_loss`, `loss_attained`, `primal_slack_iff`, `adjoint`, `dot_scale`, `dual_slack_iff`, `scaled_gap`, ... (39 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/deficiency_recovery_notes_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m21_deficiency_recovery_notes.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10572_deficiency_recovery_notes.md`, `dag/derivations/cw_migration/source/balanced_erasure_recovery/README.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.0.0.SourceDeficiencyRecoveryNotes.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10573` · M22 gluing, cycle, and cochain repair notes: 28 file bindings and section obstructions

- **Code**: `CW-M22-READMES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  code/rust/src/cognitive_warfare/tests/m22_gluing_cycle_repair_notes.rs reads all 28 copied M22 README files under dag/derivations/cw_migration/source/ and checks byte lengths, SHA-256 digests, nonempty headings, exact archived destination links across nine Lean names (PairwiseGlobalObstruction at DER-10577, ContextGraphBoundary at DER-10578, CapBoundedElimination at DER-10587, and FiniteSupportGluing at DER-10593 ported across 5 notes, plus 5 core-Rat names absent from lean4/CognitiveWarfare/Source/ and owed at OWE-8032 across 23 notes), 17 Rust source files, and 11 Rust test files, alongside ledger case counts and independent corruption, truncation, heading, and link controls. CognitiveWarfare.Source.GluingCycleRepairNotes checks the manifest partition, note-reading separation, triangle and odd-cycle Boolean obstructions, integer coboundary path telescoping and closed-cycle sums, junction-tree running-intersection gluing, and two-support gluing decomposition across 17 theorems. The crate tests code/rust/src/cognitive_warfare/tests/archived_born_support.rs (3 tests), code/rust/src/cognitive_warfare/tests/biased_cycle.rs (4 tests), code/rust/src/cognitive_warfare/tests/binary_cycle_feasibility.rs (8 tests), code/rust/src/cognitive_warfare/tests/cochain_exactness.rs (9 tests), code/rust/src/cognitive_warfare/tests/constraint_triangle.rs (2 tests), code/rust/src/cognitive_warfare/tests/context_graph_boundary.rs (5 tests), code/rust/src/cognitive_warfare/tests/finite_support_gluing.rs (9 tests), code/rust/src/cognitive_warfare/tests/odd_cycle_repair.rs (5 tests), code/rust/src/cognitive_warfare/tests/one_click_gluing.rs (7 tests), code/rust/src/cognitive_warfare/tests/probabilistic_gluing.rs (32 tests), and code/rust/src/cognitive_warfare/tests/rational_chsh_gluing.rs (4 tests) passed on 2026-11-17. Those 88 historical cases did not read the notes. Existing Lean modules stay at DER-10577, DER-10578, DER-10587, and DER-10593, and missing core-Rat ports stay at OWE-8032.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10549` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied notes stay owed beside the gluing numerals at DER-10549.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.GluingCycleRepairNotes` (`fm/lean/CognitiveWarfare/Source/GluingCycleRepairNotes.lean`) and Rust implementation `code/rust/src/cognitive_warfare/src/archived_born_support.rs`, `code/rust/src/cognitive_warfare/src/binary_cycle_feasibility.rs`, `code/rust/src/cognitive_warfare/src/cochain_exactness.rs`, `code/rust/src/cognitive_warfare/src/constraint_triangle.rs`, `code/rust/src/cognitive_warfare/src/context_graph_boundary.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing/biased_cycle.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing/common_separator.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing/componentwise.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing/elimination.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing/forest_repair.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing/running_intersection.rs`, `code/rust/src/cognitive_warfare/src/deficiency_lp/probabilistic_gluing/separator_packing.rs`, `code/rust/src/cognitive_warfare/src/finite_support_gluing.rs`, `code/rust/src/cognitive_warfare/src/odd_cycle_repair.rs`, `code/rust/src/cognitive_warfare/src/one_click_gluing.rs`, `code/rust/src/cognitive_warfare/src/rational_chsh_gluing.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: code/rust/src/cognitive_warfare/tests/m22_gluing_cycle_repair_notes.rs reads all 28 copied M22 README files under dag/derivations/cw_migration/source/ and checks byte lengths, SHA-256 digests, nonempty headings, exact archived destination links across nine Lean names (PairwiseGlobalObstruction at DER-10577, ContextGraphBoundary at DER-10578, CapBoundedElimination at DER-10587, and FiniteSupportGluing at DER-10593 ported across 5 notes, plus 5 core-Rat names absent from lean4/CognitiveWarfare/Source/ and owed at OWE-8032 across 23 notes), 17 Rust source files, and 11 Rust test files, alongside ledger case counts and independent corruption, truncation, heading, and link controls. CognitiveWarfare.Source.GluingCycleRepairNotes checks the manifest partition, note-reading separation, triangle and odd-cycle Boolean obstructions, integer coboundary path telescoping and closed-cycle sums, junction-tree running-intersection gluing, and two-support gluing decomposition across 17 theorems. The crate tests code/rust/src/cognitive_warfare/tests/archived_born_support.rs (3 tests), code/rust/src/cognitive_warfare/tests/biased_cycle.rs (4 tests), code/rust/src/cognitive_warfare/tests/binary_cycle_feasibility.rs (8 tests), code/rust/src/cognitive_warfare/tests/cochain_exactness.rs (9 tests), code/rust/src/cognitive_warfare/tests/constraint_triangle.rs (2 tests), code/rust/src/cognitive_warfare/tests/context_graph_boundary.rs (5 tests), code/rust/src/cognitive_warfare/tests/finite_support_gluing.rs (9 tests), code/rust/src/cognitive_warfare/tests/odd_cycle_repair.rs (5 tests), code/rust/src/cognitive_warfare/tests/one_click_gluing.rs (7 tests), code/rust/src/cognitive_warfare/tests/probabilistic_gluing.rs (32 tests), and code/rust/src/cognitive_warfare/tests/rational_chsh_gluing.rs (4 tests) passed on 2026-11-17. Those 88 historical cases did not read the notes. Existing Lean modules stay at DER-10577, DER-10578, DER-10587, and DER-10593, and missing core-Rat ports stay at OWE-8032.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `note_partition`, `keys_exactly_once`, `lean_partition`, `ported_owed_partition`, `rust_source_partition`, `rust_test_partition`, `triangle_pairs`, `triangle_obstruction`, `even_flips`, `odd_cycle_no_return`, `reverse_edge`, `path_telescopes`, `closed_cycle_sum`, `add_agreeing_bag`, `junction_sufficient`, `support_gluing_decomposition`, `note_reference_not_check`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/gluing_cycle_repair_notes_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m22_gluing_cycle_repair_notes.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10573_gluing_cycle_repair_notes.md`, `dag/derivations/cw_migration/source/archived_born_support/README.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.1.0.SourceGluingCycleRepairNotes.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10574` · M23 programme and protocol custody: 12 documents, 4 archive input paths, and semantic boundary

- **Code**: `CW-M23-PROGRAMME` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  code/rust/cognitive_warfare/tests/m23_programme_protocols.rs reads all twelve M23 Markdown documents under dag/derivations/cw_migration/source/documentation/ and checks their byte lengths, SHA-256 digests, first H1 headings, crosswalk and unit-taxonomy row keys, and literal path bindings in economics_benchmark/files.rs, longitudinal/archive.rs, and ranking_campaign/archive.rs (4 distinct native archive inputs vs 8 documents outside those archive lists), with corruption, truncation, heading, and missing-reference controls. CognitiveWarfare.Source.ProgrammeProtocols checks the 3+3+6 document partition, 4-input archive subset, byte-identity vs prose-truth separation, bijective 8-key crosswalk indexing, class-sum conservation under arbitrary supplied labelings, and non-interference with DER-10535 across 18 theorems. These checks establish raw-byte custody and manifest bindings; sentence-level experimental claims stay open, and atlas spine numerals remain at DER-10535.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10535` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied programme notes stay owed beside the atlas spine numerals at DER-10535.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ProgrammeProtocols` (`fm/lean/ProofChecks/CognitiveWarfare/Source/ProgrammeProtocols.lean`) and Rust implementation `code/rust/cognitive_warfare/economics_benchmark/files.rs`, `code/rust/cognitive_warfare/longitudinal/archive.rs`, `code/rust/cognitive_warfare/ranking_campaign/archive.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: code/rust/cognitive_warfare/tests/m23_programme_protocols.rs reads all twelve M23 Markdown documents under dag/derivations/cw_migration/source/documentation/ and checks their byte lengths, SHA-256 digests, first H1 headings, crosswalk and unit-taxonomy row keys, and literal path bindings in economics_benchmark/files.rs, longitudinal/archive.rs, and ranking_campaign/archive.rs (4 distinct native archive inputs vs 8 documents outside those archive lists), with corruption, truncation, heading, and missing-reference controls. CognitiveWarfare.Source.ProgrammeProtocols checks the 3+3+6 document partition, 4-input archive subset, byte-identity vs prose-truth separation, bijective 8-key crosswalk indexing, class-sum conservation under arbitrary supplied labelings, and non-interference with DER-10535 across 18 theorems. These checks establish raw-byte custody and manifest bindings; sentence-level experimental claims stay open, and atlas spine numerals remain at DER-10535.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (18)**: `inventory_complete`, `exact_partition`, `exact_archive_subset`, `self_match`, `listed_lengths_identify`, `byte_identity_within_catalogue`, `fixed_reading_of_equal_bytes`, `digest_not_prose_truth`, `digest_not_semantic_equivalence`, `changed_content_control`, `keyAt_slot`, `slot_keyAt`, `crosswalk_bijective`, `six_classes`, `classification_conservation`, `classified_counts`, `m23_writes_own_counts`, `preserves_DER_10535`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/programme_protocols_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m23_programme_protocols.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10574_programme_protocols.md`, `dag/derivations/cw_migration/source/documentation/programme/README.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/Source/ProgrammeProtocols.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10575` · Bounded binary query plans and the open-margin deadline

- **Code**: `CW-M24-ADAPTIVE-QUERIES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.AdaptiveQueries, 16 theorems check the following. A state set is feasible at depth n exactly when some plan of depth at most n fits every state. On the four-world fixture the example plan has depth 2 and returns the world, no plan of depth at most 1 does, and a fixed panel that identifies the worlds selects every query. A timed budget is met exactly when a constant answer fits, or an allowed first query of duration within the budget leaves both answer branches feasible with the remaining budget. For positive growth and an initial value below the margin, initial + growth * tick < margin holds exactly when tick is at most (margin - initial - 1) / growth. A permitted plan gives equal answers on states that the allowed queries do not separate, so such a pair with a value gap above the tolerance blocks every budget. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/adaptive_queries.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/adaptive_queries.rs (8 tests) and code/rust/cognitive_warfare/tests/intervention_planning.rs (19 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the bounded binary query plans and the open-margin deadline.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the adaptive query theorems beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.AdaptiveQueries` (`fm/lean/Aleph/0.2.4.10.0.AdaptiveQueries.lean`) and Rust implementation `code/rust/cognitive_warfare/adaptive_queries.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.AdaptiveQueries, 16 theorems check the following. A state set is feasible at depth n exactly when some plan of depth at most n fits every state. On the four-world fixture the example plan has depth 2 and returns the world, no plan of depth at most 1 does, and a fixed panel that identifies the worlds selects every query. A timed budget is met exactly when a constant answer fits, or an allowed first query of duration within the budget leaves both answer branches feasible with the remaining budget. For positive growth and an initial value below the margin, initial + growth * tick < margin holds exactly when tick is at most (margin - initial - 1) / growth. A permitted plan gives equal answers on states that the allowed queries do not separate, so such a pair with a value gap above the tolerance blocks every budget. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/adaptive_queries.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/adaptive_queries.rs (8 tests) and code/rust/cognitive_warfare/tests/intervention_planning.rs (19 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `feasible_iff_plan`, `example_depth_two`, `example_no_depth_one`, `example_fixed_panel_requires_every_query`, `example_full_panel_identifies`, `timed_feasible_split`, `branch_elapsed_le`, `constant_query_can_be_skipped`, `strict_margin_deadline`, `correction_margin_at_earlier_tick`, `certified_plan_preserves_margin`, `permitted_plan_equal_on_indistinguishable`, `query_pair_obstructs_all_budgets`, `query_fiber_midpoint`, `panel_plan_replays`, `panel_fiber_bounds_give_plan`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/adaptive_queries_verification.json`
  - **Executable Rust checks (2)**: `code/rust/cognitive_warfare/tests/adaptive_queries.rs`, `code/rust/cognitive_warfare/tests/intervention_planning.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.10.0.AdaptiveQueries.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10576` · Finite loss transfer, deficiency, and recovery bounds in integer units

- **Code**: `CW-M25-BOUNDED-LOSS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.BoundedLoss, 135 theorems check the following. For a balanced integer difference, twice its positive mass equals its absolute mass, and for any loss with values from 0 through scale the paired sum of difference and loss lies within plus or minus the positive mass times the scale, attained by a threshold loss. Integer simulation kernels keep nonnegativity and row mass, compose, and transfer risk. Scaled weak duality and a zero gap certify replayed linear-program candidates. The module also checks deficiency event, binary erasure, prior-weighted, and least-favourable bounds, report recovery and compression bounds, erasure overlap and refill bounds, priced recovery columns, and recovery segment and perturbation bounds, under the names in the receipt. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/bounded_loss.rs, code/rust/cognitive_warfare/deficiency_lp.rs, code/rust/cognitive_warfare/deficiency_lp/compression.rs, code/rust/cognitive_warfare/deficiency_lp/decision.rs, code/rust/cognitive_warfare/deficiency_lp/least_favorable.rs, code/rust/cognitive_warfare/deficiency_lp/simplex.rs, and code/rust/cognitive_warfare/deficiency_lp/support_erasure.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/bounded_loss.rs (7 tests), code/rust/cognitive_warfare/tests/deficiency.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_composition.rs (3 tests), code/rust/cognitive_warfare/tests/primal_slacks.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_decision.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_lp.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_simplex.rs (4 tests), code/rust/cognitive_warfare/tests/least_favorable.rs (3 tests), code/rust/cognitive_warfare/tests/prior_deficiency.rs (3 tests), and code/rust/cognitive_warfare/tests/task_compression.rs (39 tests) passed on 2026-11-17. These crate tests are this node's Rust checks. The weighted profile defect Lean of the same milestone is OWE-8032.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the finite loss transfer, deficiency, and recovery bounds in integer units.*
  - `DER-10545` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the bounded-loss theorems beside the deficiency numerals at DER-10545.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.BoundedLoss` (`fm/lean/Aleph/0.2.4.19.0.BoundedLoss.lean`) and Rust implementation `code/rust/cognitive_warfare/bounded_loss.rs`, `code/rust/cognitive_warfare/deficiency_lp.rs`, `code/rust/cognitive_warfare/deficiency_lp/compression.rs`, `code/rust/cognitive_warfare/deficiency_lp/decision.rs`, `code/rust/cognitive_warfare/deficiency_lp/least_favorable.rs`, `code/rust/cognitive_warfare/deficiency_lp/simplex.rs`, `code/rust/cognitive_warfare/deficiency_lp/support_erasure.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.BoundedLoss, 135 theorems check the following. For a balanced integer difference, twice its positive mass equals its absolute mass, and for any loss with values from 0 through scale the paired sum of difference and loss lies within plus or minus the positive mass times the scale, attained by a threshold loss. Integer simulation kernels keep nonnegativity and row mass, compose, and transfer risk. Scaled weak duality and a zero gap certify replayed linear-program candidates. The module also checks deficiency event, binary erasure, prior-weighted, and least-favourable bounds, report recovery and compression bounds, erasure overlap and refill bounds, priced recovery columns, and recovery segment and perturbation bounds, under the names in the receipt. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/bounded_loss.rs, code/rust/cognitive_warfare/deficiency_lp.rs, code/rust/cognitive_warfare/deficiency_lp/compression.rs, code/rust/cognitive_warfare/deficiency_lp/decision.rs, code/rust/cognitive_warfare/deficiency_lp/least_favorable.rs, code/rust/cognitive_warfare/deficiency_lp/simplex.rs, and code/rust/cognitive_warfare/deficiency_lp/support_erasure.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/bounded_loss.rs (7 tests), code/rust/cognitive_warfare/tests/deficiency.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_composition.rs (3 tests), code/rust/cognitive_warfare/tests/primal_slacks.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_decision.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_lp.rs (3 tests), code/rust/cognitive_warfare/tests/deficiency_simplex.rs (4 tests), code/rust/cognitive_warfare/tests/least_favorable.rs (3 tests), code/rust/cognitive_warfare/tests/prior_deficiency.rs (3 tests), and code/rust/cognitive_warfare/tests/task_compression.rs (39 tests) passed on 2026-11-17. These crate tests are this node's Rust checks. The weighted profile defect Lean of the same milestone is OWE-8032.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (151)**: `balanced_mass_is_half_l1`, `bounded_loss`, `attaining_loss`, `simulation_nonnegative`, `simulation_mass`, `simulation_risk_transfer`, `deficiency_event_lower`, `matching_deficiency_bound`, `binary_erasure_lower`, `binary_erasure_attainment`, `absolute_slack_le_iff`, `simulation_slack_sound`, `simulation_slack_complete`, `nonnegative_surplus_iff`, `standard_weak_duality_scaled`, `standard_zero_gap_optimal_scaled`, `replayed_candidate_optimal`, `pivot_budget_exact`, `simulation_error_le_mass`, `compose_kernel_stochastic`, `simulation_composes`, `simulation_contracts_positive_mass`, `composed_error_bound`, `dual_prices_bounded_payoff`, `common_mass_payoff_shift`, ... (151 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/bounded_loss_verification.json`
  - **Executable Rust checks (10)**: `code/rust/cognitive_warfare/tests/bounded_loss.rs`, `code/rust/cognitive_warfare/tests/deficiency.rs`, `code/rust/cognitive_warfare/tests/deficiency_composition.rs`, `code/rust/cognitive_warfare/tests/deficiency_decision.rs`, `code/rust/cognitive_warfare/tests/deficiency_lp.rs`, `code/rust/cognitive_warfare/tests/deficiency_simplex.rs`, `code/rust/cognitive_warfare/tests/least_favorable.rs`, `code/rust/cognitive_warfare/tests/primal_slacks.rs`, `code/rust/cognitive_warfare/tests/prior_deficiency.rs`, `code/rust/cognitive_warfare/tests/task_compression.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.19.0.BoundedLoss.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10577` · Three pairwise-satisfiable constraints with no common point

- **Code**: `CW-M26-PAIRWISE-OBSTRUCTION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.PairwiseGlobalObstruction, 3 theorems check the following. On points with three Bool coordinates and the constraints a = b, b = c, and c different from a, each pair of constraints has a common point, each constraint has points with every single-coordinate value, and no point meets all three. No theorem uses an axiom. The Rust port code/rust/cognitive_warfare/constraint_triangle.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/constraint_triangle.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks. The binary cycle, CHSH gluing, and one-click Lean of the same milestone is OWE-8032.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the three pairwise-satisfiable constraints with no common point.*
  - `DER-200` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the pairwise obstruction beside the CHSH repair floor at DER-200.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.PairwiseGlobalObstruction` (`fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean`) and Rust implementation `code/rust/cognitive_warfare/constraint_triangle.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.PairwiseGlobalObstruction, 3 theorems check the following. On points with three Bool coordinates and the constraints a = b, b = c, and c different from a, each pair of constraints has a common point, each constraint has points with every single-coordinate value, and no point meets all three. No theorem uses an axiom. The Rust port code/rust/cognitive_warfare/constraint_triangle.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/constraint_triangle.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks. The binary cycle, CHSH gluing, and one-click Lean of the same milestone is OWE-8032.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `pairs_satisfiable`, `singleton_projections_full`, `no_global_assignment`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/pairwise_global_obstruction_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/constraint_triangle.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10578` · Context-graph boundaries, syndromes, and the archived nine-point graph

- **Code**: `CW-M27-CONTEXT-GRAPH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.ContextGraphBoundary, 18 theorems check the following. The boundary of a walk marks its two ends. With a component root for each vertex, a Bool target is the boundary of a supported chain exactly when its syndrome is zero, exactly when it is orthogonal to the functions constant on components, and two targets have the same syndrome exactly when they differ by a boundary. A minimum boundary distance holds. On the archived graph of nine vertices, every vertex is reached from 0, a target is a boundary exactly when its parity is even, the all-ones target is not a boundary, differs from every boundary in at least one vertex and from some boundary in exactly one, and on a loopless graph a choice with one click at every vertex has the all-ones boundary, while the four-vertex star admits no such choice. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/context_graph_boundary.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/context_graph_boundary.rs (5 tests) passed on 2026-11-17. These crate tests are this node's Rust checks. The cochain exactness Lean of the same milestone is OWE-8032.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the context-graph boundaries, syndromes, and the archived nine-point graph.*
  - `DER-10553` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the context-graph theorems beside the coboundary numerals at DER-10553.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ContextGraphBoundary` (`fm/lean/Aleph/0.4.1.13.8.ContextGraphBoundary.lean`) and Rust implementation `code/rust/cognitive_warfare/context_graph_boundary.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.ContextGraphBoundary, 18 theorems check the following. The boundary of a walk marks its two ends. With a component root for each vertex, a Bool target is the boundary of a supported chain exactly when its syndrome is zero, exactly when it is orthogonal to the functions constant on components, and two targets have the same syndrome exactly when they differ by a boundary. A minimum boundary distance holds. On the archived graph of nine vertices, every vertex is reached from 0, a target is a boundary exactly when its parity is even, the all-ones target is not a boundary, differs from every boundary in at least one vertex and from some boundary in exactly one, and on a loopless graph a choice with one click at every vertex has the all-ones boundary, while the four-vertex star admits no such choice. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/context_graph_boundary.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/context_graph_boundary.rs (5 tests) passed on 2026-11-17. These crate tests are this node's Rust checks. The cochain exactness Lean of the same milestone is OWE-8032.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (36)**: `parity_counts_odd`, `walk_boundary`, `boundary_has_zero_syndrome`, `route_residual`, `boundary_iff_zero_syndrome`, `dual_null_iff_constant_on_components`, `boundary_iff_orthogonal_to_dual_null`, `same_syndrome_iff_boundary_difference`, `fixed_root_chain_realizes_its_syndrome`, `syndrome_zero_off_roots`, `minimum_boundary_distance`, `archived_context_connected`, `archived_boundary_iff_even`, `archived_ones_minimum_distance`, `archived_ones_not_a_boundary`, `even_star_ones_are_boundary`, `one_click_implies_boundary_ones`, `even_star_no_one_click`, `archived_vertex_coverage`, `count_xor_point`, `parity_append`, `parity_congr`, `parity_point`, `parity_xor`, `parity_zero`, ... (36 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/context_graph_boundary_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/context_graph_boundary.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.1.13.8.ContextGraphBoundary.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10579` · Joint report stopping within the product of two carriers

- **Code**: `CW-M28-JOINT-STOP` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.JointReportStopping, 8 theorems check the following. A report sequence that stays in a finite carrier repeats within the carrier length. The joint carrier of two lists has the product length, so a joint report repeats within left length times right length. With a decidable refusal, a first trigger exists at or below that bound, no observed-trigger stop lies past it, and the mixed-radix report attains the bound for positive width and height. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/joint_report_stopping.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/joint_report_stopping.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the joint report stopping within the product of two carriers.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the joint stopping theorems beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.JointReportStopping` (`fm/lean/Aleph/0.2.4.14.0.JointReportStopping.lean`) and Rust implementation `code/rust/cognitive_warfare/joint_report_stopping.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.JointReportStopping, 8 theorems check the following. A report sequence that stays in a finite carrier repeats within the carrier length. The joint carrier of two lists has the product length, so a joint report repeats within left length times right length. With a decidable refusal, a first trigger exists at or below that bound, no observed-trigger stop lies past it, and the mixed-radix report attains the bound for positive width and height. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/joint_report_stopping.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/joint_report_stopping.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `carrier_forces_repeat`, `joint_carrier_length`, `joint_reports_repeat`, `earliest_trigger_bounded`, `joint_stopping_exists`, `no_continuation_past_joint_bound`, `joint_stopping_bound`, `joint_stopping_bound_attained`, `list_pigeonhole`, `prefix_length`, `prefix_mem`, `prefix_nodup`, `prefix_pair`, `split_members`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/joint_report_stopping_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/joint_report_stopping.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.14.0.JointReportStopping.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10580` · Institutional and pooled belief divergence, threshold drift, and the room cascade

- **Code**: `CW-M29-DIVERGENCE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.Divergence, 16 theorems check the following. Given a preimage selector for reports, some aggregation of reports reproduces pooled belief on every state exactly when pooled belief is constant on report fibres, and two states with one report carry total residual at least their pooled gap. Normalization only raises the threshold: from 1 the flights 1, 2, 3 give thresholds 2, 3, and 4, the gap at the observed level 3 is 0 on each proper prefix and 3 after all flights, it is 0 at threshold 1, and it is never negative for thresholds below 6. Reclassification at 4 is idempotent and no aggregation of the top report reproduces pooled evidence. The room of thresholds 0, 0, 3, 3, 4 stalls at 2, one added actor of threshold 2 tips all 6, and the falsification gap is 3. The tables are stipulated assumptions, not measured quantities. Axioms used are within propext and Quot.sound. code/rust/tests/cw_divergence.rs replays the threshold drift, the gap, the reclassification, and the cascade numerals in Rust.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the institutional and pooled belief divergence, threshold drift, and the room cascade.*
  - `DER-10542` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the source divergence module beside the drift numerals at DER-10542.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.Divergence` (`fm/lean/Aleph/0.2.4.5.0.SourceDivergence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.Divergence, 16 theorems check the following. Given a preimage selector for reports, some aggregation of reports reproduces pooled belief on every state exactly when pooled belief is constant on report fibres, and two states with one report carry total residual at least their pooled gap. Normalization only raises the threshold: from 1 the flights 1, 2, 3 give thresholds 2, 3, and 4, the gap at the observed level 3 is 0 on each proper prefix and 3 after all flights, it is 0 at threshold 1, and it is never negative for thresholds below 6. Reclassification at 4 is idempotent and no aggregation of the top report reproduces pooled evidence. The room of thresholds 0, 0, 3, 3, 4 stalls at 2, one added actor of threshold 2 tips all 6, and the falsification gap is 3. The tables are stipulated assumptions, not measured quantities. Axioms used are within propext and Quot.sound. code/rust/tests/cw_divergence.rs replays the threshold drift, the gap, the reclassification, and the cascade numerals in Rust.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `zero_residual_iff`, `collision_lower_bound`, `step_mono`, `theta_mono`, `drift`, `challenger_gap`, `gap_by_prefix`, `no_drift_no_gap`, `gap_nonneg`, `local_green`, `global_red`, `kstep_mono`, `kstep_le`, `room_stalls`, `room_tips`, `falsification_gap`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/divergence_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/cw_divergence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.5.0.SourceDivergence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10581` · Observer-context replay: 90 pinned copies, report fibers, evidence changes, and authority gates

- **Code**: `CW-M30-REPLAY-OBS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The M30 manifest comprises N-OBS-01 through N-OBS-15 and U-OBS-01 through U-OBS-15 from the 2026-11-15 run, each with manuscript.md, positive.json and negative.json. code/rust/cognitive_warfare/tests/m30_replay_observer_context.rs reads these 90 destination files, checks exact directory membership, byte lengths, SHA-256 pins, manuscript fields and record roles, and singles out the mutation key in N-OBS-07/negative.json. Its semantic checks cover the N-OBS-01 collision and injective control and the U-OBS-01 fixed versus enlarged evidence sets. CognitiveWarfare.Source.ReplayObserverContext specifies the duplicate-free partition, report-fiber obstruction, Case A invariance, conditional Case B shrinkage, refusal of disallowed or retroactive updates, and separation of certification and authorization from decoder existence across 16 theorems. Binding these copies neither runs replay_observer_context.rs on them nor replaces the papers 009-014 warrant numerals at DER-10525.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10525` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied replay fixtures stay owed beside the warrant numerals at DER-10525.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReplayObserverContext` (`fm/lean/Aleph/0.8.5.8.0.SourceReplayObserverContext.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The M30 manifest comprises N-OBS-01 through N-OBS-15 and U-OBS-01 through U-OBS-15 from the 2026-11-15 run, each with manuscript.md, positive.json and negative.json. code/rust/cognitive_warfare/tests/m30_replay_observer_context.rs reads these 90 destination files, checks exact directory membership, byte lengths, SHA-256 pins, manuscript fields and record roles, and singles out the mutation key in N-OBS-07/negative.json. Its semantic checks cover the N-OBS-01 collision and injective control and the U-OBS-01 fixed versus enlarged evidence sets. CognitiveWarfare.Source.ReplayObserverContext specifies the duplicate-free partition, report-fiber obstruction, Case A invariance, conditional Case B shrinkage, refusal of disallowed or retroactive updates, and separation of certification and authorization from decoder existence across 16 theorems. Binding these copies neither runs replay_observer_context.rs on them nor replaces the papers 009-014 warrant numerals at DER-10525.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `manifest_partition`, `mem_manifest`, `key_partition`, `collision_blocks_decoder`, `same_reports_distinct_models`, `injective_no_split`, `caseA`, `cell_add`, `caseB`, `refused_update`, `decoder_after_add`, `four_world_support`, `certified_iff`, `gates_independent`, `decoder_vs_authority`, `scope_exact`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/replay_observer_context_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m30_replay_observer_context.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10581_replay_observer_context.md`, `dag/derivations/cw_migration/astra_DER-10581_audit.json`, `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/N-OBS-01/manuscript.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.8.0.SourceReplayObserverContext.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10582` · Institution replay: 90 copied files pinned, with selected warrant and recovery checks

- **Code**: `CW-M31-REPLAY-INS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the observer-context run of 2026-11-15, the binding covers N-INS-01 through N-INS-15 and U-INS-01 through U-INS-15 under dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/: 30 directories, each with manuscript.md, positive.json and negative.json. CognitiveWarfare.Source.ReplayInstitution specifies the exact manifest and the finite warrant, dilution, composition, correction-path and event-time results across 20 theorems. code/rust/cognitive_warfare/tests/m31_replay_institution.rs checks directory and leaf sets, destination byte lengths and SHA-256 pins, manuscript markers, JSON roles and mechanisms, selected finite rules, and independent negative controls. The test is separate from replay_observer_context.rs, which reads edition fixtures. This is not a semantic replay of every record pair. Paper 009 to 014 warrant numerals remain at DER-10525.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10525` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied replay fixtures stay owed beside the warrant numerals at DER-10525.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReplayInstitution` (`fm/lean/Aleph/0.8.5.7.0.SourceReplayInstitution.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the observer-context run of 2026-11-15, the binding covers N-INS-01 through N-INS-15 and U-INS-01 through U-INS-15 under dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/: 30 directories, each with manuscript.md, positive.json and negative.json. CognitiveWarfare.Source.ReplayInstitution specifies the exact manifest and the finite warrant, dilution, composition, correction-path and event-time results across 20 theorems. code/rust/cognitive_warfare/tests/m31_replay_institution.rs checks directory and leaf sets, destination byte lengths and SHA-256 pins, manuscript markers, JSON roles and mechanisms, selected finite rules, and independent negative controls. The test is separate from replay_observer_context.rs, which reads edition fixtures. This is not a semantic replay of every record pair. Paper 009 to 014 warrant numerals remain at DER-10525.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (20)**: `manifest_counts`, `manifest_iff`, `warrant_iff`, `truth_only_control`, `tracking_le_correct`, `tracking_majority`, `echo_counts`, `five_threshold`, `tie_and_wrong_majority`, `echo_threshold_neutral`, `joint_controls`, `joint_kernel`, `constant_coordinate`, `diagonal_not_enough`, `history_not_subset`, `path_gate`, `connected_but_constant`, `reopen_local_iff`, `clock_controls`, `replay_scope`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/replay_institution_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m31_replay_institution.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10582_replay_institution.md`, `dag/derivations/cw_migration/astra_DER-10582_audit.json`, `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/N-INS-01/manuscript.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.7.0.SourceReplayInstitution.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10583` · Deception-correction replay: 90 host byte pins and finite checks

- **Code**: `CW-M32-REPLAY-DEC` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the 2026-11-15 observer-context run, CognitiveWarfare.Source.ReplayDeceptionCorrection specifies the exact N-DEC-01 through N-DEC-15 and U-DEC-01 through U-DEC-15 manifest (90 files) and formalizes partial-mask separation, ordered checkpoint retention versus overwrite, fresh-receipt promotion, state-time obligations, rule-indexed validity, and storage without new mandate authority across 24 theorems. code/rust/cognitive_warfare/tests/m32_replay_deception_correction.rs reads the 90 copies, checks directory and leaf sets, byte lengths, SHA-256 digests, manuscript markers, JSON roles and mechanisms, and selected positive and negative witnesses. The edition binary replay_observer_context.rs has a separate target; this test neither runs it nor replaces DER-10525. The paper 009 to 014 warrant numerals stay at DER-10525.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10525` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied replay fixtures stay owed beside the warrant numerals at DER-10525.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReplayDeceptionCorrection` (`fm/lean/Aleph/0.8.5.5.0.SourceReplayDeceptionCorrection.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the 2026-11-15 observer-context run, CognitiveWarfare.Source.ReplayDeceptionCorrection specifies the exact N-DEC-01 through N-DEC-15 and U-DEC-01 through U-DEC-15 manifest (90 files) and formalizes partial-mask separation, ordered checkpoint retention versus overwrite, fresh-receipt promotion, state-time obligations, rule-indexed validity, and storage without new mandate authority across 24 theorems. code/rust/cognitive_warfare/tests/m32_replay_deception_correction.rs reads the 90 copies, checks directory and leaf sets, byte lengths, SHA-256 digests, manuscript markers, JSON roles and mechanisms, and selected positive and negative witnesses. The edition binary replay_observer_context.rs has a separate target; this test neither runs it nor replaces DER-10525. The paper 009 to 014 warrant numerals stay at DER-10525.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (24)**: `manifest_partition`, `manifest_iff`, `hit_iff`, `classification_total`, `overlap_refutes_separation`, `example_separated`, `four_reachable`, `remainder_reachable`, `weakening_creates_tie`, `replay_exact`, `checkpoint_retained`, `blocked_and_correction_count`, `redisplay_keeps_log`, `overwrite_loses_checkpoint`, `promotion_iff`, `repeated_receipts_do_not_promote`, `true_without_support`, `breach_needs_logged_duty`, `later_entries_no_earlier_breach`, `rule_index_cannot_be_erased`, `missing_receipt_logged`, `storage_preserves_mandate`, `pass_without_mandate`, `scope_split`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/replay_deception_correction_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m32_replay_deception_correction.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10583_replay_deception_correction.md`, `dag/derivations/cw_migration/astra_DER-10583_audit.json`, `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/N-DEC-01/manuscript.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.5.0.SourceReplayDeceptionCorrection.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10584` · Situated-practice replay: manifest and byte check for 30 copied triplets

- **Code**: `CW-M33-REPLAY-SIT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the observer-context run of 2026-11-15, CognitiveWarfare.Source.ReplaySituatedPractice specifies N-SIT-01 through N-SIT-15 and U-SIT-01 through U-SIT-15, each with manuscript.md, positive.json, and negative.json: 45 N paths and 45 U paths, across 25 theorems concerning the manifest and the stated cadence, transfer, role, CHSH, and receipt models. code/rust/cognitive_warfare/tests/m33_replay_situated_practice.rs reads the 90 copied files, checks the exact names, lengths, SHA-256 digests and record formats, and tests five selected positive/negative data contrasts. This is not a run of the original attempt scripts or of replay_observer_context.rs, which reads edition fixtures. The paper 009 to 014 warrant numerals stay at DER-10525.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10525` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied replay fixtures stay owed beside the warrant numerals at DER-10525.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReplaySituatedPractice` (`fm/lean/Aleph/0.8.5.9.0.SourceReplaySituatedPractice.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the observer-context run of 2026-11-15, CognitiveWarfare.Source.ReplaySituatedPractice specifies N-SIT-01 through N-SIT-15 and U-SIT-01 through U-SIT-15, each with manuscript.md, positive.json, and negative.json: 45 N paths and 45 U paths, across 25 theorems concerning the manifest and the stated cadence, transfer, role, CHSH, and receipt models. code/rust/cognitive_warfare/tests/m33_replay_situated_practice.rs reads the 90 copied files, checks the exact names, lengths, SHA-256 digests and record formats, and tests five selected positive/negative data contrasts. This is not a run of the original attempt scripts or of replay_observer_context.rs, which reads edition fixtures. The paper 009 to 014 warrant numerals stay at DER-10525.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (25)**: `manifest_partition`, `manifest_iff`, `cadence_value_square`, `hidden_sign`, `proxy_exit_blind`, `disclosed_sign_control`, `rehearsal_frame`, `context_leak`, `shared_question`, `positional_transfer_control`, `account_table`, `singleton_role`, `joint_not_single`, `removal_iff_private`, `each_implies_joint`, `triangle_kernel_gap`, `nonredundant_pairs`, `normalized_overlaps`, `deterministic_corners`, `chsh_gap`, `support_test`, `forcing_control`, `citations_grounded`, `finite_receipt_not_higher`, `scope_separation`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/replay_situated_practice_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m33_replay_situated_practice.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10584_replay_situated_practice.md`, `dag/derivations/cw_migration/astra_DER-10584_audit.json`, `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/N-SIT-01/manuscript.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.9.0.SourceReplaySituatedPractice.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10585` · Finite-cover replay: 90 host byte pins and local-overlap models

- **Code**: `CW-M34-REPLAY-MAT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the observer-context run of 2026-11-15, CognitiveWarfare.Source.ReplayFiniteCover specifies the 15 N-MAT and 15 U-MAT attempt directories (25 policy and 5 Bell attempts, 90 files total) and checks salience gating, overlap restriction and product laws, finite-mixture 16-atom duality, non-joint PR and Hardy-type finite tables, white-noise correlators, visibility-scaled CHSH bounds, and input separation from DER-10525 across 27 theorems. code/rust/cognitive_warfare/tests/m34_replay_finite_cover.rs checks directory and leaf partitions, exact raw byte lengths and SHA-256 digests, manuscript markers, JSON roles and mechanisms, selected positive/negative semantic contrasts, and structural byte controls. The edition binary replay_observer_context.rs is checked for path separation only and not executed on these fixtures; papers 009-014 warrant numerals remain at DER-10525.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10525` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied replay fixtures stay owed beside the warrant numerals at DER-10525.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReplayFiniteCover` (`fm/lean/Aleph/0.8.5.6.0.SourceReplayFiniteCover.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the observer-context run of 2026-11-15, CognitiveWarfare.Source.ReplayFiniteCover specifies the 15 N-MAT and 15 U-MAT attempt directories (25 policy and 5 Bell attempts, 90 files total) and checks salience gating, overlap restriction and product laws, finite-mixture 16-atom duality, non-joint PR and Hardy-type finite tables, white-noise correlators, visibility-scaled CHSH bounds, and input separation from DER-10525 across 27 theorems. code/rust/cognitive_warfare/tests/m34_replay_finite_cover.rs checks directory and leaf partitions, exact raw byte lengths and SHA-256 digests, manuscript markers, JSON roles and mechanisms, selected positive/negative semantic contrasts, and structural byte controls. The edition binary replay_observer_context.rs is checked for path separation only and not executed on these fixtures; papers 009-014 warrant numerals remain at DER-10525.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (27)**: `manifest_partition`, `replay_partition`, `salience_gate`, `overlap_necessary`, `overlap_product`, `atom_facts`, `compatible_add`, `local_overlap`, `corr_add`, `corr_scale`, `chsh_scale`, `canonical_value`, `value_add`, `value_zero`, `canonical_feasible`, `mixture_bound`, `dual_criterion`, `all_plus_infeasible`, `joint_bound`, `finite_boxes`, `no_global_joint`, `hardy_event`, `mix_corr`, `mix_score`, `visibility_to_bound`, ... (27 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/replay_finite_cover_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m34_replay_finite_cover.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10585_replay_finite_cover.md`, `dag/derivations/cw_migration/astra_DER-10585_audit.json`, `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/N-MAT-01/manuscript.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.6.0.SourceReplayFiniteCover.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10586` · Archive reading and owed-node census: five pinned snapshot files

- **Code**: `CW-M35-ARCHIVE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the observer-context run of 2026-11-15, CognitiveWarfare.Source.ArchiveOwedCensus specifies the 5-file census manifest and checks file-bucket conservation (841 + 121 + 5 + 208 = 1175), 1622 ledger rows with 447 member rows, the 999 <= 1175 distinct-digest bound, empty gap reconciliation, paper-by-paper open-obligation sums (745 + 247 + 665 + 806 = 2463), historical DAG fields (41002 nodes, papers_009_012_in_dag = false), and separation from live DAG counts across 9 theorems. code/rust/src/cognitive_warfare/tests/m35_archive_owed_census.rs verifies raw byte lengths and SHA-256 digests of the five JSON/JSONL snapshot files, recounts every bucket and subtotal, and tests corruption and subtotal-mutation controls. These checks reconcile the copied snapshot only, do not re-read another machine's archive or discharge listed obligations, and leave archive index numerals at DER-10531.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10531` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The copied census stays owed beside the archive index numerals at DER-10531.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ArchiveOwedCensus` (`fm/lean/ProofChecks/CognitiveWarfare/Source/ArchiveOwedCensus.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the observer-context run of 2026-11-15, CognitiveWarfare.Source.ArchiveOwedCensus specifies the 5-file census manifest and checks file-bucket conservation (841 + 121 + 5 + 208 = 1175), 1622 ledger rows with 447 member rows, the 999 <= 1175 distinct-digest bound, empty gap reconciliation, paper-by-paper open-obligation sums (745 + 247 + 665 + 806 = 2463), historical DAG fields (41002 nodes, papers_009_012_in_dag = false), and separation from live DAG counts across 9 theorems. code/rust/src/cognitive_warfare/tests/m35_archive_owed_census.rs verifies raw byte lengths and SHA-256 digests of the five JSON/JSONL snapshot files, recounts every bucket and subtotal, and tests corruption and subtotal-mutation controls. These checks reconcile the copied snapshot only, do not re-read another machine's archive or discharge listed obligations, and leave archive index numerals at DER-10531.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `five_file_partition`, `file_conservation`, `coverage_rows`, `distinct_le_input`, `digest_bound_at_pin`, `gaps_conservation`, `paper_conservation`, `historical_dag_fields`, `snapshot_scope`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/archive_owed_census_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/m35_archive_owed_census.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10586_archive_owed_census.md`, `dag/derivations/cw_migration/astra_DER-10586_audit.json`, `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/inventory/summary.json`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ProofChecks/CognitiveWarfare/Source/ArchiveOwedCensus.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10587` · Cap-bounded elimination search over permutations

- **Code**: `CW-M24-CAP-ELIMINATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.CapBoundedElimination, 3 theorems check the following. The candidate orders of a vertex list are exactly its permutations. A found order is a permutation that fits, and the cap search returns none exactly when no permutation fits. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/deficiency_lp/probabilistic_gluing/elimination.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/probabilistic_gluing.rs (32 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the cap-bounded elimination search over permutations.*
  - `DER-10549` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the elimination search beside the gluing numerals at DER-10549.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.CapBoundedElimination` (`fm/lean/Aleph/0.4.1.13.7.CapBoundedElimination.lean`) and Rust implementation `code/rust/cognitive_warfare/deficiency_lp/probabilistic_gluing/elimination.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.CapBoundedElimination, 3 theorems check the following. The candidate orders of a vertex list are exactly its permutations. A found order is a permutation that fits, and the cap search returns none exactly when no permutation fits. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/deficiency_lp/probabilistic_gluing/elimination.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/probabilistic_gluing.rs (32 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `mem_orders_iff_perm`, `capSearch_some`, `capSearch_none_iff`, `insert_perm`, `insert_split`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/cap_bounded_elimination_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/probabilistic_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.1.13.7.CapBoundedElimination.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10588` · Certified guarded transition planner

- **Code**: `CW-M24-GUARDED-PLANNER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.CertifiedGuardedTransitionPlanner, 5 theorems check the following. A guarded run from a safe state stays safe. A budgeted word spends at most its budget. An accepted certificate records the initial state, a safe final state, the goal, and the budget. A refusal returns the initial state. Bellman rows with strictly positive charges reach the goal under guarded execution. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/certified_guarded_transition_planner.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/certified_guarded_transition_planner.rs (5 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the certified guarded transition planner.*
  - `DER-10556` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the planner theorems beside the prefix-budget numerals at DER-10556.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.CertifiedGuardedTransitionPlanner` (`fm/lean/Aleph/0.2.4.8.0.SourceCertifiedGuardedTransitionPlanner.lean`) and Rust implementation `code/rust/cognitive_warfare/certified_guarded_transition_planner.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.CertifiedGuardedTransitionPlanner, 5 theorems check the following. A guarded run from a safe state stays safe. A budgeted word spends at most its budget. An accepted certificate records the initial state, a safe final state, the goal, and the budget. A refusal returns the initial state. Bellman rows with strictly positive charges reach the goal under guarded execution. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/certified_guarded_transition_planner.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/certified_guarded_transition_planner.rs (5 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `guardedRun_safe`, `spent_within_budget`, `accepted_contract`, `refusal_preserves_state`, `guarded_policy_reaches_goal`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/certified_guarded_transition_planner_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/certified_guarded_transition_planner.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.8.0.SourceCertifiedGuardedTransitionPlanner.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10589` · Checked archive append and recall

- **Code**: `CW-M24-CHECKED-ARCHIVE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.CheckedArchive, 2 theorems check the following. The checked append returns next exactly when next is the old rows followed by the fresh rows and is compatible. The checked recall returns a value exactly when the value is the candidate and the rows support recalling it at the label. The only axiom used is propext. The Rust port code/rust/cognitive_warfare/checked_archive.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/checked_archive.rs (4 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the checked archive append and recall.*
  - `DER-10559` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the archive theorems beside the checked-archive numerals at DER-10559.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.CheckedArchive` (`fm/lean/Aleph/0.2.4.12.0.CheckedArchive.lean`) and Rust implementation `code/rust/cognitive_warfare/checked_archive.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.CheckedArchive, 2 theorems check the following. The checked append returns next exactly when next is the old rows followed by the fresh rows and is compatible. The checked recall returns a value exactly when the value is the candidate and the rows support recalling it at the label. The only axiom used is propext. The Rust port code/rust/cognitive_warfare/checked_archive.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/checked_archive.rs (4 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `append_checked_iff`, `recall_checked_iff`, `dite_eq_left`, `ite_eq_left`, `ite_eq_right`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/checked_archive_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/checked_archive.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.12.0.CheckedArchive.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10590` · Finite prefix budget invariants

- **Code**: `CW-M24-PREFIX-BUDGET` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.FinitePrefixBudget, 2 theorems check the following. If each charge fits the budget drop up to a horizon, the spent charge plus the remaining budget stays at most the initial budget at every tick up to the horizon. With a non-increasing budget that drops strictly at each lift, the lift count plus the final budget is at most the initial budget. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/prefix_budget.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/prefix_budget.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the finite prefix budget invariants.*
  - `DER-10556` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the prefix invariants beside the prefix-budget numerals at DER-10556.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.FinitePrefixBudget` (`fm/lean/Aleph/0.2.4.13.0.FinitePrefixBudget.lean`) and Rust implementation `code/rust/cognitive_warfare/prefix_budget.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.FinitePrefixBudget, 2 theorems check the following. If each charge fits the budget drop up to a horizon, the spent charge plus the remaining budget stays at most the initial budget at every tick up to the horizon. With a non-increasing budget that drops strictly at each lift, the lift count plus the final budget is at most the initial budget. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/prefix_budget.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/prefix_budget.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `spending_prefix_invariant`, `interleaved_lift_event_bound`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/finite_prefix_budget_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/prefix_budget.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.13.0.FinitePrefixBudget.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10591` · Bounded intervention planning with finite support

- **Code**: `CW-M24-INTERVENTION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.InterventionPlanning, 43 theorems check the following. Feasibility under state-changing interventions is equivalent to a bounded plan. An action with no outcome on a believed state is not permitted. Refusal sets closed under successors refuse every budget, and ranked cost labels bound and match feasibility. Feasibility transfers under support restriction, abstraction, and exact quotients, exact quotients refine every split round, and a value or outcome difference excludes an exact merge. The intervention window is equivalent to a deadline. Enclosure feasibility is equivalent to an enclosed plan and is monotone in time. For a monotone acceptance test accepted at the upper end and refused below the lower end, the bisection returns a first deadline no later than the upper end. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/intervention_planning.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/intervention_planning.rs (19 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the bounded intervention planning with finite support.*
  - `DER-152` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the intervention planning theorems beside the query budget at DER-152.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.InterventionPlanning` (`fm/lean/Aleph/0.2.4.6.0.SourceInterventionPlanning.lean`) and Rust implementation `code/rust/cognitive_warfare/intervention_planning.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.InterventionPlanning, 43 theorems check the following. Feasibility under state-changing interventions is equivalent to a bounded plan. An action with no outcome on a believed state is not permitted. Refusal sets closed under successors refuse every budget, and ranked cost labels bound and match feasibility. Feasibility transfers under support restriction, abstraction, and exact quotients, exact quotients refine every split round, and a value or outcome difference excludes an exact merge. The intervention window is equivalent to a deadline. Enclosure feasibility is equivalent to an enclosed plan and is monotone in time. For a monotone acceptance test accepted at the upper end and refused below the lower end, the bisection returns a first deadline no later than the upper end. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/intervention_planning.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/intervention_planning.rs (19 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (47)**: `feasible_iff_plan`, `successor_in_child`, `forbidden_in_belief`, `max_child_cost_fits`, `closed_refusal_all_budgets`, `stable_winning_complement_closed`, `ranked_belief_feasible`, `cost_label_bounds_feasible`, `ranked_cost_label_exact`, `deterministic_support_membership`, `feasible_under_support_restriction`, `closed_refusal_under_support_expansion`, `abstract_child_covers_successor`, `abstraction_transfers_feasibility`, `abstraction_value_allowance`, `exact_quotient_child`, `exact_quotient_permission`, `exact_quotient_feasibility`, `exact_quotient_refines_split`, `stable_partition_realizes_quotient`, `intervention_refinement_round_limit`, `exact_quotient_refines_every_round`, `value_difference_excludes_exact_merge`, `outcome_difference_excludes_exact_merge`, `first_split_has_outcome`, ... (47 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/intervention_planning_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/intervention_planning.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.6.0.SourceInterventionPlanning.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10592` · Tap and delete card programs

- **Code**: `CW-M24-MINIMUM-RSI` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.MinimumRSI, 5 theorems check the following. A card is a list of tap and delete instructions, and program n is n taps followed by delete. Program n on any input returns the input with its first tap removed, at cost n + 1, so all programs give the same output. One step turns program n + 1 into program n at strictly lower cost, and program 0 is fixed by the step. The only axiom used is propext. The Rust port code/rust/cognitive_warfare/minimum_rsi.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/minimum_rsi.rs (1 test) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the tap and delete card programs.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the card programs beside the relational no-go at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.MinimumRSI` (`fm/lean/Aleph/0.1.6.1.0.SourceMinimumRSI.lean`) and Rust implementation `code/rust/cognitive_warfare/minimum_rsi.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.MinimumRSI, 5 theorems check the following. A card is a list of tap and delete instructions, and program n is n taps followed by delete. Program n on any input returns the input with its first tap removed, at cost n + 1, so all programs give the same output. One step turns program n + 1 into program n at strictly lower cost, and program 0 is fixed by the step. The only axiom used is propext. The Rust port code/rust/cognitive_warfare/minimum_rsi.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/minimum_rsi.rs (1 test) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `program_result_and_cost`, `all_programs_same_output`, `successor_removes_one_tap`, `strict_step_cost`, `delete_card_fixed`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/minimum_rsi_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/minimum_rsi.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.1.6.1.0.SourceMinimumRSI.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10593` · Finite-support gluing, the minimum-defect solver, and running intersection

- **Code**: `CW-M27-SUPPORT-GLUING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.FiniteSupportGluing, 18 theorems check the following. The overlap cost of two sections is zero exactly when they agree, the defect of a selection is zero exactly when it agrees pairwise, and a pairwise-agreeing selection assembles to a common extension, unique on its cover. A global function is supported exactly when some family of local supports extends to it. The solver returns none exactly when some context has empty support, and otherwise attains the minimum defect, which is zero exactly when a global supported function exists. Two overlapping pair contexts with full support have a zero-defect solution and also a selection of positive defect. On a running-intersection order, a row appended to supported earlier contexts keeps support, and join-ready contexts have a global support and a zero minimum. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/finite_support_gluing.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/finite_support_gluing.rs (9 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the finite-support gluing, the minimum-defect solver, and running intersection.*
  - `DER-10553` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the support gluing theorems beside the coboundary numerals at DER-10553.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.FiniteSupportGluing` (`fm/lean/Aleph/0.4.1.13.6.FiniteSupportGluing.lean`) and Rust implementation `code/rust/cognitive_warfare/finite_support_gluing.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.FiniteSupportGluing, 18 theorems check the following. The overlap cost of two sections is zero exactly when they agree, the defect of a selection is zero exactly when it agrees pairwise, and a pairwise-agreeing selection assembles to a common extension, unique on its cover. A global function is supported exactly when some family of local supports extends to it. The solver returns none exactly when some context has empty support, and otherwise attains the minimum defect, which is zero exactly when a global supported function exists. Two overlapping pair contexts with full support have a zero-defect solution and also a selection of positive defect. On a running-intersection order, a row appended to supported earlier contexts keeps support, and join-ready contexts have a global support and a zero minimum. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/finite_support_gluing.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/finite_support_gluing.rs (9 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (21)**: `overlap_zero_iff`, `defect_zero_iff_pairwise`, `pairwise_assembles`, `common_extension_has_zero_defect`, `extension_unique_on_cover`, `local_projection_iff_partial_support`, `partial_support_on_cover_iff_global`, `support_product_nonempty_iff`, `supported_iff_family_extension`, `solver_none_iff`, `solver_attains_minimum`, `minimum_zero_iff_global_support`, `positive_minimum_iff_no_global`, `full_support_can_disagree`, `append_row`, `extend_child`, `join_supported`, `join_minimum_zero`, `cheapest_correct`, `countP_eq_zero_local`, `incident_zero_iff`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/finite_support_gluing_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/finite_support_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.4.1.13.6.FiniteSupportGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10594` · Latency endpoints, comparison evidence, and finite stream seeds

- **Code**: `CW-M28-LATENCY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.LatencyEndpoints, 62 theorems check the following. Endpoint windows at a positive lag that all agree force a constant report, and full windows agree exactly when the report is periodic. Probe defects are zero exactly when no probe is bad, and forced agreement between ticks is equivalent to connection under the comparisons. When every stream repeats an earlier value from a seed tick on, the distinct joint states up to the last tick number at most the product of the seed palette sizes. A zero defect on the live probes forces a zero defect on the declared probes for every bad set exactly when the declared probes are among the live ones. The first covered change is detected and blocks admission. Binary comparison walks have a unique parity, and binary comparison evidence has a model exactly when no closed walk has odd parity. Finite comparison models are colourings: with three colours, two values that both differ from two distinct values are equal, and with four colours they need not be. A colouring within a mismatch budget on the required pairs exists exactly when waiving at most that many required pairs leaves the rest satisfiable as agreements. On the required pairs 0, 1 and 1, 2, each pair alone can agree under a Bool report with different values at 0 and 2, and every such report has exactly one mismatch. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/latency_endpoints.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/latency_endpoints.rs (28 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the latency endpoints, comparison evidence, and finite stream seeds.*
  - `DER-10556` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the latency theorems beside the prefix-budget numerals at DER-10556.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.LatencyEndpoints` (`fm/lean/Aleph/0.2.4.15.0.LatencyEndpoints.lean`) and Rust implementation `code/rust/cognitive_warfare/latency_endpoints.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.LatencyEndpoints, 62 theorems check the following. Endpoint windows at a positive lag that all agree force a constant report, and full windows agree exactly when the report is periodic. Probe defects are zero exactly when no probe is bad, and forced agreement between ticks is equivalent to connection under the comparisons. When every stream repeats an earlier value from a seed tick on, the distinct joint states up to the last tick number at most the product of the seed palette sizes. A zero defect on the live probes forces a zero defect on the declared probes for every bad set exactly when the declared probes are among the live ones. The first covered change is detected and blocks admission. Binary comparison walks have a unique parity, and binary comparison evidence has a model exactly when no closed walk has odd parity. Finite comparison models are colourings: with three colours, two values that both differ from two distinct values are equal, and with four colours they need not be. A colouring within a mismatch budget on the required pairs exists exactly when waiving at most that many required pairs leaves the rest satisfiable as agreements. On the required pairs 0, 1 and 1, 2, each pair alone can agree under a Bool report with different values at 0 and 2, and every such report has exactly one mismatch. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/latency_endpoints.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/latency_endpoints.rs (28 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (76)**: `constant_window_agrees`, `full_windows_iff_periodic`, `clipped_windows_force_constant`, `alternating_lag_two_agrees`, `zero_probe_defect_iff`, `positive_probe_defect_iff`, `endpoint_defect_zero_iff`, `comparison_connectivity_iff`, `disconnected_ticks_can_differ`, `forced_agreement_iff_connected`, `earlier_comparison_connects_prefix`, `changing_lags_can_hide_changes`, `copies_trace_to_seed`, `seed_product_bounds_distinct`, `common_source_forces_repeat`, `lag_three_admits_three_steps`, `seed_palette_mem_iff`, `seed_palette_capacity`, `palette_tuple_count`, `finite_stream_seed_product_bound`, `finite_stream_seed_carrier_bound`, `bounded_staleness_supplies_seed_copies`, `probe_defect_live_partition`, `live_zero_transfer_iff_declared_covered`, `declared_gluing_iff_no_issues`, ... (76 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/latency_endpoints_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/latency_endpoints.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.15.0.LatencyEndpoints.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10595` · Report fibres under update words and memory encodings

- **Code**: `CW-M28-REPORT-FIBRES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.ReportFibers, 19 theorems check the following. If every update preserves report fibres, equal reports stay equal after any word, and the converse holds. Equality at depth n is equality after every word of length at most n, and a depth that does not grow at the next step gives equality after all words. Given a complete action list and decidable reports, two states first split at depth n exactly when some distinguishing word has length n and none is shorter, and a shortest distinguishing word has no loop shared by both runs. Guarded steps accept safe moves, keep the state otherwise, and keep safety along a run. A memory encoding that commutes with the updates and decodes the report predicts every future report, so equal memories give equal futures. The reversed pair commutes with the pair step, the first bit alone fails after a swap, a commuting memory with c values needs c at least the number of states that some future word separates pairwise, and an encoding with a section whose fibres carry equal reports and are kept by every update decodes the report through its representatives. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/report_fibers.rs, code/rust/cognitive_warfare/memory_updates.rs, and code/rust/cognitive_warfare/guarded_updates.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/report_fibers.rs (2 tests), code/rust/cognitive_warfare/tests/distinguishing_update_words.rs (4 tests), code/rust/cognitive_warfare/tests/future_equivalence_partition.rs (4 tests), code/rust/cognitive_warfare/tests/future_memory.rs (3 tests), code/rust/cognitive_warfare/tests/memory_updates.rs (3 tests), and code/rust/cognitive_warfare/tests/guarded_updates.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the report fibres under update words and memory encodings.*
  - `DER-10561` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the report fibre theorems beside the stop and memory numerals at DER-10561.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReportFibers` (`fm/lean/Aleph/0.2.4.16.0.ReportFibers.lean`) and Rust implementation `code/rust/cognitive_warfare/report_fibers.rs`, `code/rust/cognitive_warfare/memory_updates.rs`, `code/rust/cognitive_warfare/guarded_updates.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.ReportFibers, 19 theorems check the following. If every update preserves report fibres, equal reports stay equal after any word, and the converse holds. Equality at depth n is equality after every word of length at most n, and a depth that does not grow at the next step gives equality after all words. Given a complete action list and decidable reports, two states first split at depth n exactly when some distinguishing word has length n and none is shorter, and a shortest distinguishing word has no loop shared by both runs. Guarded steps accept safe moves, keep the state otherwise, and keep safety along a run. A memory encoding that commutes with the updates and decodes the report predicts every future report, so equal memories give equal futures. The reversed pair commutes with the pair step, the first bit alone fails after a swap, a commuting memory with c values needs c at least the number of states that some future word separates pairwise, and an encoding with a section whose fibres carry equal reports and are kept by every update decodes the report through its representatives. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/report_fibers.rs, code/rust/cognitive_warfare/memory_updates.rs, and code/rust/cognitive_warfare/guarded_updates.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/report_fibers.rs (2 tests), code/rust/cognitive_warfare/tests/distinguishing_update_words.rs (4 tests), code/rust/cognitive_warfare/tests/future_equivalence_partition.rs (4 tests), code/rust/cognitive_warfare/tests/future_memory.rs (3 tests), code/rust/cognitive_warfare/tests/memory_updates.rs (3 tests), and code/rust/cognitive_warfare/tests/guarded_updates.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (28)**: `report_eq_after_word`, `fibers_preserved_from_all_words`, `sameAtDepth_iff_bounded_words`, `fixed_depth_iff_all_words`, `first_split_iff_shortest_word`, `shortest_word_has_no_pair_loop`, `guarded_step_accepts`, `guarded_step_retains`, `guarded_run_preserves`, `guarded_overwrite_refuses`, `guarded_overwrites_preserve`, `encoded_run_commutes`, `decoded_run_agrees`, `equal_memory_preserves_future`, `reversed_pair_commutes`, `reversed_pair_reads_after_word`, `first_bit_fails_after_swap`, `future_classes_require_memory`, `stable_partition_realizes_memory`, `dite_eq_left`, `exists_not_of_not_forall_mem`, `ite_eq_left`, `ite_eq_right`, `mem_remOne`, `nodup_len_le`, ... (28 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/report_fibers_verification.json`
  - **Executable Rust checks (6)**: `code/rust/cognitive_warfare/tests/distinguishing_update_words.rs`, `code/rust/cognitive_warfare/tests/future_equivalence_partition.rs`, `code/rust/cognitive_warfare/tests/future_memory.rs`, `code/rust/cognitive_warfare/tests/guarded_updates.rs`, `code/rust/cognitive_warfare/tests/memory_updates.rs`, `code/rust/cognitive_warfare/tests/report_fibers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.16.0.ReportFibers.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10596` · Report-grounded ranking, admission budgets, and sync horizons

- **Code**: `CW-M28-GROUNDED-RANKING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.ReportGroundedRanking, 33 theorems check the following. A report collision excludes dominance, adjacent improvement gives pairwise improvement under transitivity, and a grounded trace has distinct reports, so a rank on reports exists exactly when the trace reports are distinct and the trace length is bounded by the carrier. Grounding is equivalent to factoring through an order on reports, unique on the image. Admission under a strictly charged budget fails within the initial budget, and with uncharged steps the combined bound of budget and carrier holds and is attained. Decision ticks with a stride stay within (n + 1) times the stride. Hold-sync and uniform-sync refusals occur within their stated bounds, which are attained, and the refusal routes, a fresh hold-sync refusal, and a uniform-sync order that fails before the lag are recorded. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/report_grounded_ranking.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/report_grounded_ranking.rs (10 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the report-grounded ranking, admission budgets, and sync horizons.*
  - `DER-154` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the grounded ranking theorems beside report-grounded improvement at DER-154.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ReportGroundedRanking` (`fm/lean/Aleph/0.2.4.7.0.SourceReportGroundedRanking.lean`) and Rust implementation `code/rust/cognitive_warfare/report_grounded_ranking.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.ReportGroundedRanking, 33 theorems check the following. A report collision excludes dominance, adjacent improvement gives pairwise improvement under transitivity, and a grounded trace has distinct reports, so a rank on reports exists exactly when the trace reports are distinct and the trace length is bounded by the carrier. Grounding is equivalent to factoring through an order on reports, unique on the image. Admission under a strictly charged budget fails within the initial budget, and with uncharged steps the combined bound of budget and carrier holds and is attained. Decision ticks with a stride stay within (n + 1) times the stride. Hold-sync and uniform-sync refusals occur within their stated bounds, which are attained, and the refusal routes, a fresh hold-sync refusal, and a uniform-sync order that fails before the lag are recorded. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/report_grounded_ranking.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/report_grounded_ranking.rs (10 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (40)**: `collision_excludes_dominance`, `adjacent_implies_pairwise`, `grounded_trace_distinct`, `distinct_reports_have_index_rank`, `trace_rank_iff_distinct`, `grounded_trace_carrier_bound`, `report_order_agrees`, `grounding_iff_report_factor`, `report_factor_unique_on_image`, `report_order_strict`, `failed_step_before_capacity`, `step_into_repeat_can_improve`, `admitted_prefix_budget`, `admission_fails_by_budget`, `admission_fails_by_combined_bound`, `combined_admission_bound_attained`, `mixed_prefix_budget`, `charged_count_within_budget`, `mixed_admission_fails_by_budget`, `mixed_admission_combined_bound`, `uncharged_chain_bypasses_budget`, `mixed_admission_bound_attained`, `decision_tick_bound`, `hold_sync_first_refusal_bound`, `hold_sync_bound_attained`, ... (40 total declarations)
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/report_grounded_ranking_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/report_grounded_ranking.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.7.0.SourceReportGroundedRanking.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10597` · Shared report ranking exists exactly for acyclic relations

- **Code**: `CW-M28-SHARED-RANKING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.SharedReportRanking, 6 theorems check the following. A ranking excludes cycles, an acyclic chain has distinct entries, and an acyclic relation on a finite covering carrier has a rank bounded by the carrier length, so a shared rank exists exactly when the relation is acyclic, also for the relation of a finite family of traces. On three reports, the three relations 0 to 1 with 1 to 2, 1 to 2 with 2 to 0, and 2 to 0 with 0 to 1 each have a rank, and their union has none. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/shared_report_ranking.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/shared_report_ranking.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the shared report ranking exists exactly for acyclic relations.*
  - `DER-10562` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the shared ranking theorems beside the ranking numerals at DER-10562.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.SharedReportRanking` (`fm/lean/Aleph/0.2.4.17.0.SharedReportRanking.lean`) and Rust implementation `code/rust/cognitive_warfare/shared_report_ranking.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.SharedReportRanking, 6 theorems check the following. A ranking excludes cycles, an acyclic chain has distinct entries, and an acyclic relation on a finite covering carrier has a rank bounded by the carrier length, so a shared rank exists exactly when the relation is acyclic, also for the relation of a finite family of traces. On three reports, the three relations 0 to 1 with 1 to 2, 1 to 2 with 2 to 0, and 2 to 0 with 0 to 1 each have a rank, and their union has none. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/shared_report_ranking.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/shared_report_ranking.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (20)**: `ranking_excludes_cycles`, `acyclic_chain_distinct`, `acyclic_has_bounded_rank`, `shared_rank_iff_acyclic`, `trace_family_rank_iff_acyclic`, `pairwise_rankings_can_fail_jointly`, `adjacentB_iff`, `bestBelow_cases`, `bestBelow_ge`, `chain_snoc`, `chain_split`, `dropFirst_keeps`, `dropFirst_length`, `height_dominates`, `height_outside`, `height_pos`, `height_witness`, `nodup_length_le`, `reaches_member`, `tail_covered`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/shared_report_ranking_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/shared_report_ranking.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.17.0.SharedReportRanking.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10598` · Whole-fibre acceptance is the greatest sound report-only acceptor

- **Code**: `CW-M28-WHOLE-FIBRE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.WholeFiberAcceptance, 3 theorems check the following. Accepting a report when every state with that report is correct is sound, every sound report-only acceptor accepts only such reports, and a report that no state has is accepted. No theorem uses an axiom. The Rust port code/rust/cognitive_warfare/whole_fiber.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/whole_fiber.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the whole-fibre acceptance is the greatest sound report-only acceptor.*
  - `DER-153` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the whole-fibre theorems beside report-only acceptance at DER-153.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.WholeFiberAcceptance` (`fm/lean/Aleph/0.2.4.18.0.WholeFiberAcceptance.lean`) and Rust implementation `code/rust/cognitive_warfare/whole_fiber.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.WholeFiberAcceptance, 3 theorems check the following. Accepting a report when every state with that report is correct is sound, every sound report-only acceptor accepts only such reports, and a report that no state has is accepted. No theorem uses an axiom. The Rust port code/rust/cognitive_warfare/whole_fiber.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/whole_fiber.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `whole_fiber_sound`, `whole_fiber_maximal`, `empty_fiber_accepted`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/whole_fiber_acceptance_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/whole_fiber.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.18.0.WholeFiberAcceptance.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10599` · Fibre minimax in integer units with half-integer centres

- **Code**: `CW-M29-FIBRE-MINIMAX` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.FiberMinimax, 3 theorems check the following. With twice a prediction and twice an error allowance, a value between lo and hi is within hi - lo of the centre lo + hi, two endpoints within a radius force hi - lo at most the radius, and when every fibre has width at most the radius and one fibre attains it, the midpoint decoder meets the radius and every decoder needs an allowance of at least the radius. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/fiber_minimax.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/fiber_minimax.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the fibre minimax in integer units with half-integer centres.*
  - `DER-219` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the integer-unit minimax beside the decoder minimax at DER-219.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.FiberMinimax` (`fm/lean/Aleph/0.6.4.2.5.FiberMinimax.lean`) and Rust implementation `code/rust/cognitive_warfare/fiber_minimax.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.FiberMinimax, 3 theorems check the following. With twice a prediction and twice an error allowance, a value between lo and hi is within hi - lo of the centre lo + hi, two endpoints within a radius force hi - lo at most the radius, and when every fibre has width at most the radius and one fibre attains it, the midpoint decoder meets the radius and every decoder needs an allowance of at least the radius. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/fiber_minimax.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/fiber_minimax.rs (3 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `midpoint_within`, `endpoints_force_radius`, `attained_minimax`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/fiber_minimax_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/fiber_minimax.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.6.4.2.5.FiberMinimax.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10600` · Inquiry boundary: an old grammar ignores the second bit

- **Code**: `CW-M29-INQUIRY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.InquiryBoundary, 8 theorems check the following. Every question of the old grammar gives equal answers on records with the same first bit, so the second bit is not definable there, while the expanded grammar reads it. The first bit recovers the current question and not the future one, and no deterministic postprocessing repairs a supplied collision. Calibration on one context does not force transfer to the other. Without a mandate there is no authorization, and a present field can hold invalid evidence. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/lib.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/inquiry_boundary.rs (15 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the inquiry boundary: an old grammar ignores the second bit.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the inquiry boundary beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.InquiryBoundary` (`fm/lean/CognitiveWarfare/Source/InquiryBoundary.lean`) and Rust implementation `code/rust/cognitive_warfare/lib.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.InquiryBoundary, 8 theorems check the following. Every question of the old grammar gives equal answers on records with the same first bit, so the second bit is not definable there, while the expanded grammar reads it. The first bit recovers the current question and not the future one, and no deterministic postprocessing repairs a supplied collision. Calibration on one context does not force transfer to the other. Without a mandate there is no authorization, and a present field can hold invalid evidence. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/lib.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/inquiry_boundary.rs (15 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `old_questions_ignore_second`, `second_not_old_definable`, `expanded_second`, `current_recoverable_future_not`, `postprocess_cannot_repair_collision`, `calibration_does_not_force_transfer`, `no_mandate_no_authorization`, `present_can_be_invalid`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/inquiry_boundary_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/inquiry_boundary.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/CognitiveWarfare/Source/InquiryBoundary.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10601` · Institutions core: relative non-identification and image recovery

- **Code**: `CW-M29-INSTITUTIONS-CORE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.InstitutionsCore, 8 theorems check the following. An admitted relation that preserves an invariant cannot relate states that the invariant separates. A question is recoverable from a summary exactly when it is constant on the summary fibres of the actual image, for one question and for a profile of questions. A side record recovers a question exactly when the question is constant on states with equal summary and equal side value, so distinct answers on one summary need distinct side codes. The equalities a = b and b = c with c different from a are contradictory, and a jointly acceptable action is acceptable to each party. This is the Paper 002 core with the image as a quotient, and InquiryBoundary imports it. Axioms used are within propext and Quot.sound.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the institutions core: relative non-identification and image recovery.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the institutions core beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.InstitutionsCore` (`fm/lean/Aleph/0.2.4.9.0.InstitutionRecovery.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.InstitutionsCore, 8 theorems check the following. An admitted relation that preserves an invariant cannot relate states that the invariant separates. A question is recoverable from a summary exactly when it is constant on the summary fibres of the actual image, for one question and for a profile of questions. A side record recovers a question exactly when the question is constant on states with equal summary and equal side value, so distinct answers on one summary need distinct side codes. The equalities a = b and b = c with c different from a are contradictory, and a jointly acceptable action is acceptable to each party. This is the Paper 002 core with the image as a quotient, and InquiryBoundary imports it. Axioms used are within propext and Quot.sound.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `relative_non_identification`, `recoverable_iff_fiber_constant`, `profile_fiber_constant_iff`, `profile_recoverable_iff`, `side_recovery_iff`, `distinct_answers_require_distinct_side_codes`, `joint_constraint_obstruction`, `joint_action_respects_each_constraint`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/institutions_core_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.2.4.9.0.InstitutionRecovery.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10602` · Proof-knowledge obligations on the reserve split

- **Code**: `CW-M29-PROOF-KNOWLEDGE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In CognitiveWarfare.Source.ProofKnowledgeObligations, 5 theorems check the following. A reserve a from 0 through 120 is compatible with observations of b when each observed b equals 100 - a, and the target asks 0 at most a and 0 at most 100 - a. An empty compatible set is never supported, the observation 20 supports the target, the observation -20 leaves compatible values that all miss the target, the observations 20 and -20 together leave none, and release without a mandate is refused. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/proof_obligations.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/proof_obligations.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission for the proof-knowledge obligations on the reserve split.*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Records the proof-knowledge theorems beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.Source.ProofKnowledgeObligations` (`fm/lean/Aleph/0.8.5.3.0.SourceProofKnowledgeObligations.lean`) and Rust implementation `code/rust/cognitive_warfare/proof_obligations.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In CognitiveWarfare.Source.ProofKnowledgeObligations, 5 theorems check the following. A reserve a from 0 through 120 is compatible with observations of b when each observed b equals 100 - a, and the target asks 0 at most a and 0 at most 100 - a. An empty compatible set is never supported, the observation 20 supports the target, the observation -20 leaves compatible values that all miss the target, the observations 20 and -20 together leave none, and release without a mandate is refused. Axioms used are within propext and Quot.sound. The Rust port code/rust/cognitive_warfare/proof_obligations.rs is listed under rust_modules, and its crate tests code/rust/cognitive_warfare/tests/proof_obligations.rs (2 tests) passed on 2026-11-17. These crate tests are this node's Rust checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `empty_never_supported`, `matched_positive_supported`, `matched_negative_refutes`, `conflicting_observations_empty`, `release_requires_mandate`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/proof_knowledge_obligations_verification.json`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/proof_obligations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.8.5.3.0.SourceProofKnowledgeObligations.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8032` · Five core-Rat Lean files of the source are not carried

- **Code**: `CW-RAT-LEAN-OWED` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  WeightedProfileDefect, RationalChshGluing, BinaryCycleFeasibility, OneClickGluing, and CochainExactness of the source repository use core Rat and grind, which bring in Classical.choice, so they are not in lean4/CognitiveWarfare/Source and none of their theorems is checked here. Porting them to the repository's Q rationals is owed. Bounded loss of the same milestones is DER-10576, the pairwise obstruction is DER-10577, and the context-graph boundary is DER-10578.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10576` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The core-Rat files stay owed beside the bounded-loss theorems at DER-10576.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: WeightedProfileDefect, RationalChshGluing, BinaryCycleFeasibility, OneClickGluing, and CochainExactness of the source repository use core Rat and grind, which bring in Classical.choice, so they are not in lean4/CognitiveWarfare/Source and none of their theorems is checked here. Porting them to the repository's Q rationals is owed. Bounded loss of the same milestones is DER-10576, the pairwise obstruction is DER-10577, and the context-graph boundary is DER-10578.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/source/weighted_profile_defect/README.md`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8033` · Rust port of three Python replays of the source, checked by crate tests

- **Code**: `CW-PY-REPLAY-PORT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The source replays bell_neg_mass_next20/replay_next20.py and papers_009_011/replay_papers_009_011.py, with its test test_papers_009_011.py, are ported to Rust in code/rust/cognitive_warfare: src/archived_lean.rs, src/papers_009_011.rs with its seven submodules, and the bins replay_bell_neg_mass_next20 and replay_papers_009_011; the bin replay_observer_context was changed to share src/archived_lean.rs. On 2026-11-17 the crate test code/rust/cognitive_warfare/tests/papers_009_011.rs passed its 23 tests and both bins exited 0. The Bell bin elaborates the archived BellNegMass.lean with Lean 4.35.0, and its fresh receipt equalled dag/derivations/cw_migration/source/bell_neg_mass_next20/receipt.json. The papers bin's fresh Lean axiom output equalled the three committed axiom receipts, and its four suites equalled their committed JSON receipts. With no Python here, the source's Python-to-Rust cross-checks are replaced by these comparisons with committed receipts. The crate test is this node's Rust check; the two bins are not test files and are not Rust checks here. The DAG validator records a discharge only through a DERIVED node with Lean theorems, and no such node checks the port: the registered Lean of papers 009 to 014 at DER-10525 states other results, and the archived Lean that the papers bin replays is not registered in lean4/: it is elaborated with Lean 4.35.0, and two SituatedInquiry theorems use Classical.choice. So the node stays open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-10517` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The Bell replay port stays owed beside the paper 003 Bell numerals at DER-10517.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: The source replays bell_neg_mass_next20/replay_next20.py and papers_009_011/replay_papers_009_011.py, with its test test_papers_009_011.py, are ported to Rust in code/rust/cognitive_warfare: src/archived_lean.rs, src/papers_009_011.rs with its seven submodules, and the bins replay_bell_neg_mass_next20 and replay_papers_009_011; the bin replay_observer_context was changed to share src/archived_lean.rs. On 2026-11-17 the crate test code/rust/cognitive_warfare/tests/papers_009_011.rs passed its 23 tests and both bins exited 0. The Bell bin elaborates the archived BellNegMass.lean with Lean 4.35.0, and its fresh receipt equalled dag/derivations/cw_migration/source/bell_neg_mass_next20/receipt.json. The papers bin's fresh Lean axiom output equalled the three committed axiom receipts, and its four suites equalled their committed JSON receipts. With no Python here, the source's Python-to-Rust cross-checks are replaced by these comparisons with committed receipts. The crate test is this node's Rust check; the two bins are not test files and are not Rust checks here. The DAG validator records a discharge only through a DERIVED node with Lean theorems, and no such node checks the port: the registered Lean of papers 009 to 014 at DER-10525 states other results, and the archived Lean that the papers bin replays is not registered in lean4/: it is elaborated with Lean 4.35.0, and two SituatedInquiry theorems use Classical.choice. So the node stays open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/papers_009_011.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/cw_migration/source/bell_neg_mass_next20/receipt.json`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-8034` · Institution Lean module builds but has no receipt

- **Code**: `CW-M29-INSTITUTION-RECEIPT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  CognitiveWarfare.Source.Institution builds in the CognitiveWarfareSource library, but it imports Std.Tactic, whose source the receipt checker cannot hash, and its bytes are pinned by code/rust/cognitive_warfare/proof_obligations.rs, so the import is not dropped here. It has no receipt, and its 8 theorems are not in the Lean inventory. They stay owed. The proof-knowledge theorems are DER-10602.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host admission stays required while this node is owed.*
  - `DER-209` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The institution receipt stays owed beside the side-record minimum at DER-209.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: CognitiveWarfare.Source.Institution builds in the CognitiveWarfareSource library, but it imports Std.Tactic, whose source the receipt checker cannot hash, and its bytes are pinned by code/rust/cognitive_warfare/proof_obligations.rs, so the import is not dropped here. It has no receipt, and its 8 theorems are not in the Lean inventory. They stay owed. The proof-knowledge theorems are DER-10602.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `fm/lean/Aleph/0.3.5.6.0.SourceInstitution.lean`, `dag/derivations/cw_migration/der_10568_bulk_registration.md`, `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-10605` · Finite observation adequacy for a declared capability profile

- **Code**: `CW-AST03-CAPABILITY-ADEQUACY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied list of candidate models, a fixed observation map with decidable equality on observations, and a separately declared profile with a fallback value, equality of observations implies equality of profiles on the list exactly when a decoder recovers the profile there. With decidable profile equality the pair-separation criterion is equivalent. Cloning the observation preserves adequacy. Two candidate models pass the precommitted calibration scope and differ on a transfer task. The supplied transfer scope and threshold two separate them, while threshold one does not. Missing sources yield the same public record and preclude a decoder for that profile. An accessible source separates the two models in this fixture and absence stays distinct from a negative answer. The theorem takes the candidate list and profile as inputs.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the Lean core terms for the finite decoder and separation claims.*
  - `DER-13010` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Instantiates summary descent with the public observation and external capability profile on the candidate list.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.CapabilityAdequacy` (`fm/lean/CognitiveWarfare/CapabilityAdequacy.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied list of candidate models, a fixed observation map with decidable equality on observations, and a separately declared profile with a fallback value, equality of observations implies equality of profiles on the list exactly when a decoder recovers the profile there. With decidable profile equality the pair-separation criterion is equivalent. Cloning the observation preserves adequacy. Two candidate models pass the precommitted calibration scope and differ on a transfer task. The supplied transfer scope and threshold two separate them, while threshold one does not. Missing sources yield the same public record and preclude a decoder for that profile. An accessible source separates the two models in this fixture and absence stays distinct from a negative answer. The theorem takes the candidate list and profile as inputs.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `adequate_iff_decoder`, `adequate_iff_separates`, `clone_preserves_adequacy`, `same_public_different_capability_no_decoder`, `omitted_transfer_task`, `shifted_scope_restores_separation`, `threshold_can_collapse_the_comparison`, `missing_source_no_public_decoder`, `accessible_source_reveals_the_declared_capability`, `missing_source_distinct_from_negative_answer`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/capability_adequacy_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/AST03_AST06_FOLLOWUP.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/CognitiveWarfare/CapabilityAdequacy.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10606` · Source-checking policies tie on the 27-case shared-schedule replay

- **Code**: `CW-AST06-PAIRED-SOURCE-CONTROL` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `ast06_shared_probe_fixture_terms`
- **1. Statement and Terms (`holds_on`)**:
  On the 27 synthetic submissions generated at seed 20261115, the warrant audit and the independently implemented source-checking verdict rule use the same trusted receipt registry and the same metered probe schedule per case. The warrant audit selects the schedule and the control reissues it. Both produce 3 supported, 12 refuted, 11 unresolved, and 1 scope or inconsistency refusal with 0 wrong decisions at 19 probe units each. Decision coverage matches in both the calibration and held-out splits. The fixture labels grade the decisions. The result applies to verdicts on these observations. Independently chosen schedules, probe acquisition outside the model, and attribution fall outside the comparison.
  *Terms required*: `S0_lean_core_host`, `ast06_shared_probe_fixture_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the host terms required by the DAG registration. The verdict comparison is checked in Rust.*
  - `OWE-8040` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the fixed corpus, receipt registry and labels, shared probe schedule, and unit-cost model.*
  - `DER-10525` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Tests a source-checking verdict control beside the earlier split-fibre and warrant fixtures.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/cognitive_warfare/blind_source.rs`, `code/rust/cognitive_warfare/blind_source/strong_control.rs`, `code/rust/cognitive_warfare/bin/replay_ast06.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `ast06_shared_probe_fixture_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: On the 27 synthetic submissions generated at seed 20261115, the warrant audit and the independently implemented source-checking verdict rule use the same trusted receipt registry and the same metered probe schedule per case. The warrant audit selects the schedule and the control reissues it. Both produce 3 supported, 12 refuted, 11 unresolved, and 1 scope or inconsistency refusal with 0 wrong decisions at 19 probe units each. Decision coverage matches in both the calibration and held-out splits. The fixture labels grade the decisions. The result applies to verdicts on these observations. Independently chosen schedules, probe acquisition outside the model, and attribution fall outside the comparison.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/cognitive_warfare/tests/blind_source_strong_control.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/AST03_AST06_FOLLOWUP.md`, `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/receipts/ast06_strong_comparison.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-8040`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10607` · The distinct-voice suppression classifier refuses self-blocking

- **Code**: `CW-DISTINCT-VOICE-SUPPRESSION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the Paper 011 Attempt type, a corrector equal to the blocking voice yields the notSuppression class and exposes zero payload. When the voices differ, the guard preserves the source-bound Papers009to014 classification. The logged distinct-voice fixture exposes payload 3, the dropped fixture is droppedSuppression, and the no-write-access fixture is notSuppression.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the Lean core terms for the correction classifier.*
  - `DER-10528` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Adds the distinct-voice guard to the source-bound correction classifier.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.SuppressionCorrection` (`fm/lean/CognitiveWarfare/SuppressionCorrection.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the Paper 011 Attempt type, a corrector equal to the blocking voice yields the notSuppression class and exposes zero payload. When the voices differ, the guard preserves the source-bound Papers009to014 classification. The logged distinct-voice fixture exposes payload 3, the dropped fixture is droppedSuppression, and the no-write-access fixture is notSuppression.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `self_block_refused`, `distinct_voice_preserves_classification`, `logged_block_retains_payload`, `dropped_and_no_access_keep_distinct_outcomes`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/suppression_correction_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/AST03_AST06_FOLLOWUP.md`, `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/lean4/SourceAudit.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/CognitiveWarfare/SuppressionCorrection.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-8040` · Supplied synthetic corpus and paired probe terms for AST-06

- **Code**: `CW-AST06-FIXTURE-TERMS` · **Bucket**: `OWED` · **Status Detail**: `SUPPLIED_HOST_TERMS` · **Holds On (`holds_on`)**: `ast06_shared_probe_fixture_terms`
- **1. Statement and Terms (`holds_on`)**:
  The Rust fixture supplies seed 20261115, the 27 submissions, trusted receipt registry, synthetic probe replies, grading labels, two provenance-disjoint splits and a unit charge per probe call. Both rules get the same per-case probe schedule selected by the warrant audit and the same per-case probe budget. The control decides independently after reissuing the schedule. Only the grading harness uses fixture labels to score predictions. These terms specify the comparison without a claim about an external population.
  *Terms required*: `ast06_shared_probe_fixture_terms`.
- **2. Input Nodes and Typed Edges**:
  - No upstream DAG edges (root term, intake boundary, or self-contained floor node).
- **3. Argument, Construction, or Counterexample**:
  Supplied host term or unfreezing choice boundary (`status_detail: SUPPLIED_HOST_TERMS`). Declares the explicit agreement terms (`ast06_shared_probe_fixture_terms`) supplied to downstream derivations rather than an open proof target: The Rust fixture supplies seed 20261115, the 27 submissions, trusted receipt registry, synthetic probe replies, grading labels, two provenance-disjoint splits and a unit charge per probe call. Both rules get the same per-case probe schedule selected by the warrant audit and the same per-case probe budget. The control decides independently after reissuing the schedule. Only the grading harness uses fixture labels to score predictions. These terms specify the comparison without a claim about an external population.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/AST03_AST06_FOLLOWUP.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Supplied agreement term boundary (`bucket: OWED`, `status_detail: SUPPLIED_HOST_TERMS`). Holds by explicit agreement between the parties on terms (`ast06_shared_probe_fixture_terms`).

---

### `DER-10608` · Observer completion by panels and binary plans

- **Code**: `CW-OBSERVER-COMPLETION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A decoder on the supplied case list exists exactly when the panel covers every target-distinct pair tied by the initial report. A permitted tree agrees on states with equal allowed replies. Witnesses include a Boolean (0,1,1) bundle ban, a four-world unit-cost path of two with all three identities required in every decoding support, and disjoint joint supports with equal full coordinate marginals. Path and union billing are separate contracts. The general six-optimizer hierarchy and solver validation have separate argument and execution evidence.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for observer completion by panels and binary plans.*
  - `DER-10575` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Supplies the binary plan, evaluation, elapsed cost, permissions and permitted-plan agreement theorem used by the observer module.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.ObserverCompletion` (`fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A decoder on the supplied case list exists exactly when the panel covers every target-distinct pair tied by the initial report. A permitted tree agrees on states with equal allowed replies. Witnesses include a Boolean (0,1,1) bundle ban, a four-world unit-cost path of two with all three identities required in every decoding support, and disjoint joint supports with equal full coordinate marginals. Path and union billing are separate contracts. The general six-optimizer hierarchy and solver validation have separate argument and execution evidence.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (18)**: `find_some_mem_and_true`, `find_some_of_mem_true`, `list_map_eq_iff`, `find_diff_in_list`, `panel_decodes_iff_covers_unresolved`, `two_case_strict_vs_signedOff`, `pair_covered_locally_yet_jointly_banned`, `pair_covered_mutation_probe2_eq_target_solvable`, `adaptive_tree_factors_through_union_panel`, `four_world_tree_cost_two`, `four_world_panel_requires_all_three`, `non_cartesian_joint_disjoint_same_marginals`, `per_fiber_panel_strictly_beats_global`, `planUsesOnly_weaken`, `planUsesOnly_usesProbe`, `usesProbe_sound`, `four_world_union_vs_path_billing`, `non_cartesian_joint_disjoint_same_full_marginals`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/observer_completion_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/when_a_joint_ban_leaves_every_panel_split/CAND-03_constrained_observer_completion_hierarchy.md`, `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/paper_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-10609` · Benchmark adequacy and conditional preservation of warrant

- **Code**: `CW-BENCHMARK-WARRANT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For all reports r : α → Option α, benchmark warrant implies external warrant iff every external target-distinct pair is in benchmark scope with different benchmark answers. The proof requires decidable equality on the carrier and both target types, and decidable benchmark membership. There is no finite-carrier term. Reports warranting a pair-subsuming anchor inherit external warrant; a successor refining an anchor-warranted predecessor on the anchor does too. The declarations assume their preservation premises.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for benchmark adequacy and conditional preservation of warrant.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `CognitiveWarfare.BenchmarkWarrant` (`fm/lean/Aleph/0.6.4.3.0.BenchmarkWarrant.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For all reports r : α → Option α, benchmark warrant implies external warrant iff every external target-distinct pair is in benchmark scope with different benchmark answers. The proof requires decidable equality on the carrier and both target types, and decidable benchmark membership. There is no finite-carrier term. Reports warranting a pair-subsuming anchor inherit external warrant; a successor refining an anchor-warranted predecessor on the anchor does too. The declarations assume their preservation premises.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `benchmark_adequate_for_all_reports_iff`, `rsi_anchored_chain_preserves_adequacy`, `rsi_kernel_refining_step_preserves_adequacy`
  - **Lean verification receipt**: `dag/derivations/cw_migration/evidence/lean_receipts/benchmark_warrant_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/when_benchmark_warrant_transfers/cand-05_adequacy_rsi_multiturn_ci_and_preregistration.md`, `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/paper_claim_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Aleph/0.6.4.3.0.BenchmarkWarrant.lean`; no unconstructed continuum or external physical closure is claimed.
