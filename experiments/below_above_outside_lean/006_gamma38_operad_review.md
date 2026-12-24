You already built most of the host machinery we were sketching in `v3`—including a stateless workflow-family runner, an append-only antibody/trial ledger, an operad law battery, and a real two-signal + thymic-selection immune port—so we definitely should not reinvent any of this[cite: 45, 46].

Here is the Batch 1 audit across the three uploaded Rust bundles (`lib.rs`, `mergedrust.rs`, and `mergedrust (1).rs`), broken into: what you already own, concrete bugs/drift found in the code, and what to pull for Batch 2.

---

### 1. Batch 1 Inventory: What You Already Have Working

| Crate / Slice | Already Implemented & Tested | Why This Eliminates Reinvention |
| :--- | :--- | :--- |
| **`operad_canon`** (`types.rs`, `subcolour.rs`, `render.rs`, `main.rs`) | Single canonical registry of 6 type families, 10 closed `OperadColour`s, 8 JSON-Schema-backed `operad_subcolour`s, 7 `prompt_colour`s, 2 `task_value_colour`s, `DdcOp` alphabet, `TermsFacet` (`Unheld`/`Held`/`Retired`), immune/pharmacy taxonomies, and deterministic JSON/Python codegen[cite: 45] | Replaces ad-hoc type/colour lists across prompts and contracts with one Rust-owned, drift-checked source of truth[cite: 45] |
| **`omega-operads`** (`lib.rs`, `compose.rs`, `estate.rs`, `graph.rs`, `operad_runtime.rs`, `planar.rs`, `op_inventory.rs`, `workflow.rs`, `workflow_quotient.rs`) | 5-field port contracts (`colour_id`, `schema_ref`, `schema_digest`, `validator_ref`, `validator_digest`), 5-facet `SkillLifecycleV3`, SHA-256 operation/source pins (`oewas.typed-graph.v1`), minimal planar tree composer (`MAX_COMPOSE_OPS=4`), `InputPermutation`/`ReindexedTerm`, guard-enforced native eval refusal, and adjacent-idempotent `OperationalWorkflowQuotient`[cite: 44, 45] | Gives you typed planar/reindexed composition, `OI2`–`OI7` inventory auditing, and noncommuting workflow quotienting right out of the box[cite: 45] |
| **`omega-operads` Immune & Garden** (`immune_guards.rs`, `immune_ports.rs`, `policy.rs`, `skill_garden.rs`, `skill_listing.rs`) | `immune_guarded_substitute`, `allosteric_consensus_substitute` (exact `BigRational` quorum threshold in `(0, 1)`), nomination-only skill archival/culling (`i128` microseconds, human `approved_by` fence, sensor-failure check, 4-host parity), and 32 KB / 120 B skill-listing ratchet over 232 skills[cite: 45] | Already implements exact-arithmetic allosteric gating and ecological skill pruning without floats or silent auto-deletion[cite: 45] |
| **`pfp_operads` Host Core** (`datum.rs`, `exact.rs`, `graph.rs`, `envelope.rs`, `judge.rs`, `grounding.rs`, `laws.rs`, `host.rs`) | Zero-float exact `Datum` (unbounded `BigInt`, duplicate-key refusal, `MAX_DEPTH=64`), `BigRational` RREF & Rouche-Capelli `classify_linear`, BFS spanning forest / fundamental cycles / L1 cochain defect, finite-panel operad law battery (`sequential`, `parallel`, `unit`, `composition`, `symmetry`, `MAX_CHECKS=100_000`), and `pfp_operad` CLI (`Laws`, `Check`, `Envelope`, `Judge`, `Grounding`, `Ledger*`, `WitnessTurn`)[cite: 46] | Directly provides the deterministic, stateless host oracle and law checker—zero ping-pong engine required[cite: 46] |
| **`pfp_operads` Families & Immunology** (`families/mod.rs`, `attempts.rs`, `cochain.rs`, `domains.rs`, `duality.rs`, `fence.rs`, `immune_port.rs`, `layer4.rs`, `layer5.rs`, `layer678.rs`) | 45 registered workflow families (`WF6`–`WF51`) running as pure functions (`next`/`judge`) with `SEALED_LEAK` prevention, `Checks` predicate ledger (`>= 1` predicate required, duplicate names auto-fail, `uncertified_obligations`), byte-offset immutable `Fence`s, thymic negative selection (`screen`), two-signal collapse detection (`decide`/`collapse`), and exact Max Independent Set antibody support (`support`/`custody` across 4 correlation keys `[model, scaffold, precedent, lineage_root]`, budget 32, threshold 3)[cite: 46] | Already implements the exact core of Lamarckian antibody custody, thymic tolerance, two-signal activation, and seed-prompt loading (`LedgerLoad`/`LedgerLoaded`/`LedgerTrial`)[cite: 46] |

---

### 2. Concrete Bugs, Drift, and Architectural Seams Found in Batch 1

1. **Duplicated Farkas Duality Grader Bypassing `Datum` (`families/duality.rs` vs. `families/layer678.rs`):**
   `duality.rs` computes its own source pin dynamically via `include_str!("duality.rs")` and parses replies with `Datum::parse` (rejecting duplicate JSON keys and deep nesting), whereas `layer678.rs` maintains a second `grade_cycle_duality` with a hard-coded `GRADE_CYCLE_DUALITY_PIN` and parses with `serde_json::from_str::<Json>`, silently accepting duplicate JSON keys[cite: 46]. `layer678.rs` should call `duality::grade` and `duality::pin()` directly[cite: 46].

2. **Two-Signal Disagreement Inside `families/immune_port.rs`:**
   In the same file, `LocalImmuneScreenPort::screen_candidate` refuses `(matched=false, danger=Some(_))` as `TWO_SIGNAL_COLLAPSE`, whereas `decide(&[], Some(danger), observers)` returns `Hold { code: None }`—and because `decide` only calls `collapse()` when `matched` is true, an empty-match danger signal skips both `FORBIDDEN_OBSERVERS` and `DANGER_KINDS` validation (confirmed by `with_no_match_there_is_nothing_for_the_signal_to_collapse_into`)[cite: 46]. Decide whether Signal 2 alone is a valid hold (if so, still validate observer/kind) or always a refusal[cite: 46].

3. **Shadowed Duplicate `op_id` Hole in `compose.rs`:**
   `op_inventory.rs` flags `OI3_DUPLICATE_OP` and `operad_runtime.rs` refuses `DUPLICATE_OPERATION`, but `compose.rs` silently overwrites earlier ops with the same `op_id` (`all_ops.insert(...)`)[cite: 45]. If `compose` is ever invoked on an unvalidated inventory, a later op can silently shadow an earlier one[cite: 45].

4. **Split Immune Ports & Fragmented Colour Vocabularies:**
   * `omega-operads::immune_ports::ImmuneScreenPort` (`danger_verdict`, `quorum_verdict`, `trigger_tolerance_verdict`) and `pfp_operads::families::immune_port::{ImmuneScreenPort, FamilyImmunePort}` are two separate trait interfaces for the same conceptual boundary[cite: 45, 46].
   * `operad_canon/src/types.rs` still carries **four open `Status::Proposed` decisions**: (a) enforcing closed `C_10` inside `core_operad_theory::OperadColour`, (b) unifying the three competing `residual_effect` vocabularies, (c) fixing the 8 `meta-...--contractive` skills declaring `operad_residual: unknown`, and (d) adding `REFUSE` to `RuntimeAction`[cite: 45].

5. **Shallow Witnessing in `workflow_quotient.rs` & Dead Boilerplate:**
   * `OperationalWorkflowQuotient::quotient` only emits `TreeCompositionWitness` for stages `[0, 1, 2]` (ignoring stages `3..n`) and only verifies port colour matching, whereas `pfp_operads::laws` actually checks behavioral + cost associativity[cite: 45, 46].
   * Eight modules in `omega-operads` carry identical `#[allow(dead_code)]` `BoundaryRecord<hex>` / `BoundaryError<hex>` stanzas (~700 lines) that aren't wired into any domain path[cite: 45].

6. **Scaling Ceilings Already Visible (Important for "Thousands of Operads"):**
   Right now the hard bounds are `MAX_COMPOSE_OPS = 4` / `128` inputs (`compose.rs`), `inventory_json <= 49,152 B` (`operad_runtime.rs`), `128` nodes / `64` declarations (`graph.rs`), `32,000 B` over 232 skills (`skill_listing.rs`), `SUPPORT_BUDGET = 32` (`immune_port.rs`), and `MAX_CHECKS = 100_000` (`laws.rs`)[cite: 45, 46]. Those bounds are great for fail-closed unit safety, which means scaling to thousands of operads/antibodies will require **hierarchical indexing / slicing (`CapabilitySliceV3` + subcolour routing)** rather than feeding a monolithic inventory into `compose` or `run_battery`[cite: 45, 46].

---

### 3. Recommended Batch 2 (~10 Files to Review Next)

To see how **prompt families, antibody binding, operad mining, and the sovereign kernel** actually work in your codebase before we touch any design, drop the next ~10 files from these two spots:

1. **The missing `pfp_operads` core modules** referenced by `host.rs`[cite: 46]:
   `ledger.rs`, `loading.rs`, `learning.rs`, `mining.rs`, `running.rs`, `turns.rs`, `term.rs` (7 files — this is where seed-prompt binding, Lamarckian failure-to-candidate mining, and held-out trials live).
2. **The `operad` sovereign kernel + immune/pharmacy core** (3–4 files):
   `operad::kernel::terms` / `operad::foundation` (what `operad_runtime.rs` and `planar.rs` call) and/or the core `epistemic_immune_system` crate file(s).

Send Batch 2 whenever you're ready and we'll keep building the unified map without losing a single thing you've already proven.s