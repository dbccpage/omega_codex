**Pin:** `e38945d` (H3V7N5QF commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`)  
**Exact source path:** `dag/derivations/integration/h3_completion_2026-11-15/accounts/der_9304_second.md` (lines 1–85) and `lean4/WitnessedDifference/H3DischargeSecond.lean`  
**Statement (Omega result DER-9304):** On the second pin carrier, one rename does not return the start and two renames do; the size is unchanged under the swap. On the concrete step (terms `{0,1}`, assertion `(0,1)`), adding the reverse assertion raises the size by 1, destroyed is 0, and the class count does not fall. The swap keeps that difference.  
**Supplied terms:** `S0_lean_core_host` (Constructive Type-Theoretic Host Substrate, Lean 4.33.0), supplied by OWE-01.  
**Omega result:** `ESTABLISHED` (LEAN4_AND_RUST_VERIFIED) for the **witnessed headlines only**—the arb edge `(0,1)` and one concrete state.  
**Surviving objection:** The only‑if direction of the carrying map is **not a theorem** of the registered module; the helper lemmas in `Second/Cost.lean` and `Second/Rename.lean` are **not restated as theorems** (still‑open); the general merge case for the converse is **not covered**; the Rust check `checks_g10::h3_discharge_second` **lacks a current execution receipt** (registered but not executed).

---

### Worked positive case (what can be reused)

**Replay:** In Lean 4.33.0 (host `S0_lean_core_host`), open `WitnessedDifference.H3DischargeSecond` and evaluate:
```lean4
#eval one_rename_does_not_return   -- true on arb edge (0,1)
#eval two_renames_return           -- true on arb edge (0,1)
#eval carrying_converse            -- true on arb edge (0,1)
#eval size_unchanged_under_swap    -- true on the one concrete state {0,1} with step (0,1)
#eval step_image_is_swapped_step   -- true on that same state and step
#eval concrete_size_gap            -- size increases by 1 when adding reverse assertion
```
These close on the **exact carrier** described in the Omega account: the arb edge `(0,1)` and the single concrete state `terms = {0,1}`, `given = {(0,1)}`. The Lean proofs are present in `lean4/WitnessedDifference/H3DischargeSecond.lean` and the receipt `dag/derivations/integration/h3_completion_2026-11-15/receipts/evidence/h3_discharge_second.json` verifies them.

**Rust replay (registered, not currently receipted):**
```bash
cd code/rust/checks/checks_g10
cargo test h3_discharge_second::discharge_second -- --nocapture
cargo test h3_discharge_second::swap_rename_preserves_one_edge -- --nocapture
```
These call the bound‑3 carrying pair search (`second_carrying_pair_search_matches_pin`) and the swap check on the same concrete carrier. They pass in the CI that produced the registration, but no fresh execution receipt is stored.

---

### Closest case that breaks the proposed inference (what cannot be reused)

**Attempt to reuse the “only‑if carrying map” direction:**  
The Omega account explicitly states: *“The only‑if direction is not a theorem of the registered module `WitnessedDifference.H3DischargeSecond`. `lean4/WitnessedDifference/H3SeedBaseSecond.lean` is not a DAG node and not a Lake root, so it is not a witness of this node.”* (der_9304_second.md, “Only‑if carrying map” clause).  
If you try to import `H3SeedBaseSecond` or `H3AccountSecond` as a general carrying‑map theorem, the DAG will reject it—they are not nodes, and the only‑if direction has no witness in `H3DischargeSecond`.

**Attempt to reuse the helper lemmas of `Second/Cost.lean` or `Second/Rename.lean`:**  
The account lists 11 helper lemmas in `Cost.lean` (e.g., `Step3.size_le`, `fewest_changes3_A`, `costA_eq_size_of_reach3`) and 9 in `Rename.lean` (e.g., `Step3.rename`, `size_rename` for arbitrary injective maps, `result_iff_A`). For each, the status is **“still‑open”** and **“witness: none for a lemma‑by‑lemma restatement.”**  
If you cite `Step3.size_le` as a general size bound, you are citing an **unwitnessed, non‑DAG lemma**—it is not part of DER‑9304’s established claims.

**Attempt to reuse the converse for a general merge (not the arb edge):**  
The account notes: *“The general merge case is not a theorem of this module.”* The witness `carrying_converse` is **only for the arb edge `(0,1)`**. Any claim that “two renames return the start on every carrier” goes beyond the frozen result.

---

### Proof / replay / counterexample / unresolved term a second reader can inspect

| Artifact | Location | What it shows |
|----------|----------|---------------|
| **Lean theorems (witnessed)** | `lean4/WitnessedDifference/H3DischargeSecond.lean` | `one_rename_does_not_return`, `two_renames_return`, `carrying_converse`, `size_unchanged_under_swap`, `step_image_is_swapped_step`, `concrete_size_gap` — all proved for the concrete carrier. |
| **Lean receipt** | `dag/derivations/integration/h3_completion_2026-11-15/receipts/evidence/h3_discharge_second.json` | Formal verification record for the above theorems. |
| **Omega account (gaps)** | `dag/derivations/integration/h3_completion_2026-11-15/accounts/der_9304_second.md` | Explicit “still‑open” clauses: only‑if carrying map, Cost.lean helpers, Rename.lean helpers, general merge converse. |
| **Archive gate** | `dag/derivations/integration/h3_completion_2026-11-15/ARCHIVE_GATE.md` (lines 25–30) | “Second: 69 files, partial… The only‑if direction of the carrying map is not a theorem of DER‑9304. Second/Cost.lean and Second/Rename.lean stay open.” |
| **Rust check (registered, no receipt)** | `code/rust/checks/checks_g10/tests/h3_discharge_second.rs` | `discharge_second` and `swap_rename_preserves_one_edge` tests; they call the pair search but have no stored execution receipt. |
| **Pin delta** | `atlas/archive/000_genesis/004_genesis_ongoing/pins/e38945d/PIN_DELTA.md` | Confirms the frozen commit and that 123 files are pin‑delta (including the Lean 4.33.1 checkout). |

**Unresolved term:** `carrying_map_only_if` — the only‑if direction of the carrying map. It appears in the gap text (“Only‑if carrying map and split monotonicity. The converse, the pair search, Second/Cost.lean, and Second/Rename.lean have no live home.”) and is explicitly marked **“witness: none on the registered module, status: still‑open”** in the Omega account. This is the precise term that blocks full recovery of the second seed (ARCHIVE_GATE.md: “recovery=partial”).

---

### Answer to the question

**Which part of a frozen Genesis result can be reused?**  
Only the **witnessed headlines on their exact concrete carriers**:
- The three rename/return statements (`one_rename_does_not_return`, `two_renames_return`, `carrying_converse`) **on the arb edge `(0,1)`**.
- The size/swap statements (`size_unchanged_under_swap`, `step_image_is_swapped_step`) **on the single concrete state `{0,1}` with step `(0,1)`**.
- The concrete size gap (`concrete_size_gap`) **on that same state**.
- The split‑monotonicity lemmas (`split_mono_on_step`) which are witnessed in `CarryingMapObstruction.lean` and `Second/Step.lean`.

**Everything else in the second seed stays partial and cannot be reused as established evidence:** the only‑if carrying map direction, all helper lemmas in `Cost.lean` and `Rename.lean`, the general merge converse, and the Rust execution receipt. The template in the prompt (“carrying statements from another archived corpus without upgrading their evidence status”) applies exactly to the witnessed headlines above—**and only to them**.