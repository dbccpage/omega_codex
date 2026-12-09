# Detailed Plan: `experiments/pfp/operads/` `v0.0` -> `v1.0RC` (Days 2–7)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** `PROPOSED` (awaiting human review — no execution started).  
**Terms (`holds_on`):** Starts from verified Day-1 `v0.0` baseline (`OP-01`–`OP-17` verified; `OP-18`–`OP-21` `OPEN`; `OP-22`–`OP-24` `NONCLAIM` in [`paper_claim_ledger.md`](../operads/paper_claim_ledger.md)). Every daily slice closes only when standalone `lean` (`4.33.0`), zero-float Python `unittest`, offline Rust `cargo test` + `clippy`, and `parity_vectors.json` parity all pass.

---

## 1. Day-1 Baseline Snapshot (Already Complete)

Verified components in [`experiments/pfp/operads/`](../operads/README.md):
- **Lean `4.33.0`:** [`lean4/PfpOperads.lean`](../operads/lean4/PfpOperads.lean) (`52` public theorems, `import Init` only, `0` `sorry`/`axiom`/`Classical.choice`).
- **Python `3.12`:** [`code/pfp_operads/`](../operads/code/pfp_operads) (`11` modules: `__init__.py`, `__main__.py`, `cli.py`, `colours.py`, `inventory.py`, `planar.py`, `polarized.py`, `receipts.py`, `resolver.py`, `slices.py`, `treg_residual.py`) + [`code/tests/`](../operads/code/tests) (`4` test files, `20/20` pass, `0` floats).
- **Rust `1.99.0`:** [`code/rust/`](../operads/code/rust/Cargo.toml) (`11` `src/*.rs` modules: `colours.rs`, `json.rs`, `lib.rs`, `planar.rs`, `polarized.rs`, `ratio.rs`, `receipt.rs`, `resolver.rs`, `sha256.rs`, `slices.rs`, `treg.rs`; `4` integration test files, `20/20` pass, `clippy` clean, `0` external deps, `0` `f32`/`f64`).
- **Parity & Docs:** [`parity_vectors.json`](../operads/code/tests/parity_vectors.json), [`docs/`](../operads/docs/01_architecture_v0.md), [`paper.md`](../operads/paper.md), [`paper_claim_ledger.md`](../operads/paper_claim_ledger.md).

---

## 2. Day-by-Day Execution Plan (Days 2–7)

### Day 2 — Subcolour Refinement (`Base.sub`) & 5-Axis Lifecycle Facets (`OP-18`)
- **Primary Sources:** `anomalon@98fca6ef:omega_engine/crates_rs/omega_operad_canon/src/{types.rs,subcolour.rs}`, `pfp@7f3eb7d1:operads/skill_operad/resolver/subcolour_schema.py`, `pfp@7f3eb7d1:operads/skill_operad/yaml/operad_types/01_capabilities_and_lifecycle.yaml`, `pfp@7f3eb7d1:lean4/OperationTreeFold.lean`, [`008_oeop/atlas/26_spec_op_inventory_v2.md`](../../../education/9_omega_engine_documentation/008_oeop/atlas/26_spec_op_inventory_v2.md).
- **Exact Targets:**
  - **Lean (`lean4/`):** Add closed `Subcolour` (8 settled `Base.sub` values: `Audit.hype_hits`, `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.layout_findings`, `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`), `PortType` (`base Colour | refined Subcolour`), erasure `erasePort : PortType -> Colour`, and 5-axis lifecycle record (`DeclarationFacet`, `SchemaBindingFacet`, `ExecutorBindingFacet`, `ValidationFacet`, `TermsFacet`). Prove `WellTyped` erasure preservation (`WellTypedRefined t -> WellTyped (eraseTree t)`) and sequential/parallel associativity over `PortType`.
  - **Python & Rust:** Add strict `Base.sub` parser (`INVALID_SUBCOLOUR` / `OI2_PORT` / `OI5_REFINES` parity), 5-axis lifecycle validation on `OperadOp`, and `OpResolver` subcolour-aware matching (an `Audit.verdict` output satisfies `Audit` or `Audit.verdict`, while `Audit.hype_hits` refuses `Audit.verdict` with `COLOUR_MISMATCH`).
  - **Parity Vectors:** Append subcolour refinement, coarse-to-fine rejection, and leaf-swap vectors to `parity_vectors.json`.
- **Falsifier / Exit Check:** Swapping `Audit.hype_hits` and `Audit.verdict` on adjacent leaves fails composition/resolution with `COLOUR_MISMATCH` identically in Lean, Python, and Rust.

### Day 3 — Polarized 4-Polarity Triad & `eis/` `ImmuneScreenPort` (`OP-19`)
- **Primary Sources:** `anomalon@98fca6ef:omega_engine_operads/domain/pfp_operad/`, `pfp@7f3eb7d1:operads/domain/anti_skills/`, `pfp@7f3eb7d1:eis/domain/{ports.py,danger_gate.py,thymus.py}`, [`008_oeop/atlas/13_spec_polarized_operad_and_anti_skills.md`](../../../education/9_omega_engine_documentation/008_oeop/atlas/13_spec_polarized_operad_and_anti_skills.md).
- **Exact Targets:**
  - **Lean (`lean4/`):** Extend `Polarity` to 4 variants (`constructive`, `interrogative`, `corrective`, `gate`). Prove Prime Law 4 (detection–repair orthogonality: a `corrective` op cannot clear a gate without re-running `interrogative` inspection) and Prime Law 8 (non-erasure of findings across `corrective` steps).
  - **Python & Rust:** Support `VERTEX`, `EDGE`, and `TREE` anti-op grafts with dual-control fixture checks (each anti-op requires both a positive failure fixture and a benign control). Define `ImmuneScreenPort` interface consumed by `operads/` and create the minimal fail-closed `experiments/pfp/eis/` adapter slice.
- **Falsifier / Exit Check:** Unbound `ImmuneScreenPort`, missing benign control, or firing `GATE` detector halts with `DETECTOR_UNAVAILABLE` / `POLARITY_BLOCKED` and zero constructive executor invocations.

### Day 4 — Single-Source `operad_canon.json` Drift Gate & `actors/` Slice Manifests (`OP-20`)
- **Primary Sources:** `pfp@7f3eb7d1:operads/canon/operad_canon.json`, `pfp@7f3eb7d1:operads/skill_operad/yaml/operad_types/*.yaml` (6 YAML files), `pfp@7f3eb7d1:operads/skill_operad/skill_compiler/operad_type_registry.py`.
- **Exact Targets:**
  - **Canon & Drift Gate:** Author normalized `experiments/pfp/operads/canon/operad_canon.json` (using `Terms` instead of `Admission`) and a drift checker verifying `declares` (exact set equality), `uses` (subset), and `part` (union equality) across Lean, Python, Rust, and YAML type specs—exiting non-zero on any drift.
  - **`actors/` Seam:** Populate concrete 4-wing `AgentSlice` manifests (`Techne`, `Panepistimion`, `Ooutwire`, `Thanatos`) in `experiments/pfp/actors/` (fixing legacy empty `{"agents": {}}`), plus cross-wing orthogonality rule requiring at least two distinct wings on review compositions.
  - **Inventory Intake:** Port bounded `op_inventory.yaml` + `rules_registry.yaml` validation (rejecting ungrounded `residual_effect: contractive` claims without witness receipts).
- **Falsifier / Exit Check:** Adding an undeclared variant to `colours.py` or `colours.rs`, leaving a wing empty, or staging a single-wing self-review fails the drift/confinement gate with exit code `1`.

### Day 5 — Rust-Owned `OperadPlan`, Bounded Host Executors & `workflows/` DDC Tapes (`OP-21` Part 1)
- **Primary Sources:** `pfp@7f3eb7d1:operads/skill_operad/resolver/{executors.py,native_runtime.py}`, `pfp@7f3eb7d1:pfp_core/operad_pipe.py`, [`008_oeop/atlas/27_spec_op_resolver.md`](../../../education/9_omega_engine_documentation/008_oeop/atlas/27_spec_op_resolver.md), [`008_oeop/levels/level_10_higher_operad_and_ddc_tape_execution.md`](../../../education/9_omega_engine_documentation/008_oeop/levels/level_10_higher_operad_and_ddc_tape_execution.md).
- **Exact Targets:**
  - **Rust `OperadPlan` Emitter:** Rust constructs the validated post-order execution schedule (`OperadPlan` with pre-bound slot inputs, wing checks, and expected output colour) and exports canonical JSON; Python host callbacks execute bounded pure/read-only steps strictly in the Rust-emitted order without re-planning.
  - **Poisoned-Oracle Control:** Test confirming that a deliberately scrambled/poisoned Python resolver candidate cannot alter the Rust-emitted `OperadPlan` schedule or bypass `POLARITY_BLOCKED` / `SLICE_VIOLATION` gates.
  - **`workflows/` DDC Tape Seam:** Create minimal `experiments/pfp/workflows/` append-only hash-chained ledger consuming `OperadPlan` steps tagged with the 8-letter DDC alphabet (`E, R, C, I, Λ, D, M, T`), recording head commitment `(total_entries, last_entry_digest)` and multi-run `ResidualTracker` trajectories.
- **Falsifier / Exit Check:** Truncating any tail entry of a DDC receipt log fails ledger verification; poisoned Python oracle fails to reorder or bypass Rust `OperadPlan` steps.

### Day 6 — 4-Valued `StructureBench`, `pciv/` Intake Firewall & `institutions/` Review Packets (`OP-21` Part 2)
- **Primary Sources:** `pfp@7f3eb7d1:operads/structurebench/{evaluator.py,pass_to_master.py,strict_json.py}`, `pfp@7f3eb7d1:pciv/domain/`, `pfp@7f3eb7d1:governance/tools/`.
- **Exact Targets:**
  - **`StructureBench` Evaluator (Python & Rust):** Implement 4-valued `ConstraintOutcome` (`SATISFIED | VIOLATED | UNVERIFIABLE | NOT_APPLICABLE`), explicit `C1` (unary), `C2` (cross-artifact bijection/hash binding), and `C3` (`PASS_TO_MASTER` obligation) checks where `is_clean()` requires all applicable constraints `SATISFIED` (zero vacuous `NOT_APPLICABLE`-only passes).
  - **`pciv/` Intake Seam:** Minimal `experiments/pfp/pciv/` candidate envelope emitting `PROPOSED`-only candidate ops/anti-ops into `operads/` inventory checks (hostile self-promotion returns `AUTHORITY_VIOLATION`).
  - **`institutions/` Review Packet Seam:** Minimal `experiments/pfp/institutions/` formatter bundling `DeliberationReceipt` chains, `StructureBench` verdicts, and `TregSupervisor` receipts into human sign-off packets (`AuthorityEffect: None`).
- **Falsifier / Exit Check:** Single `UNVERIFIABLE` constraint fails `is_clean()`; all-`NOT_APPLICABLE` constraint list fails non-vacuity guard; candidate attempting `TermsFacet = Admitted` without human receipt fails with `AUTHORITY_VIOLATION`.

### Day 7 — `v1.0RC` Hardening, Offline Replay Harness & Human Sign-Off ADR
- **Exact Targets:**
  - Single offline replay script (`experiments/pfp/operads/code/tests/run_v1rc_replay.py`) executing all checks end-to-end without network access:
    1. Standalone `lean` (`4.33.0`) + axiom/sorry/Mathlib audit across all `lean4/*.lean` files.
    2. Python `unittest` suite + zero-float / zero-assert / zero-legacy-import AST scan + canon drift check.
    3. Standalone Rust `cargo test --offline` + `cargo clippy --offline -- -D warnings` + zero-`f32`/`f64` scan.
    4. Cross-language `parity_vectors.json` verification (composition, subcolours, resolver, `StructureBench`, Treg, somatic decay, DDC receipts).
    5. Claim-hygiene, `terms`-terminology, and relative Markdown link check across `experiments/pfp/operads/`.
  - Sync [`paper.md`](../operads/paper.md), [`paper_claim_ledger.md`](../operads/paper_claim_ledger.md) (updating `OP-18`–`OP-21` only to statuses observed in actual tool runs, keeping `OP-22`–`OP-24` as `NONCLAIM`), and [`README.md`](../operads/README.md).
  - Write `experiments/pfp/operads/docs/03_v1rc_signoff_adr.md` (strictly `AuthorityEffect: None`) listing exact candidate modules for human author decision on post-Day-7 graduation into `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/`.
- **Falsifier / Exit Check:** Double-run of the offline replay harness yields deterministic, zero-warning pass with identical digests and clean `git status` outside `experiments/pfp/`.

---

## 3. Recommended Swarm Slicing for Days 2–7

If executed via `/swarm`, preserve strict non-overlapping file ownership per day:
- **`lean-author`**: `experiments/pfp/operads/lean4/` (never runs `lake build`).
- **`python-author`**: `experiments/pfp/operads/code/pfp_operads/`, `code/tests/`, and `canon/`.
- **`rust-author`**: `experiments/pfp/operads/code/rust/` (updates `parity_vectors.rs` against Python's `parity_vectors.json`).
- **`seam-author`**: thin Day-3..Day-6 interface adapters in `experiments/pfp/{eis,actors,workflows,pciv,institutions}/` (strictly separated from `operads/` internals).
- **`paper-author`**: `experiments/pfp/operads/{README.md,paper.md,paper_claim_ledger.md,docs/}` (updates numbers only after `verifier` checks pass).
- **`verifier`** (read-only): runs all gates after each day and blocks promotion on any defect.

### Re-Plan Triggers During Execution
- Any active `lake` or `cargo` build on the host collides with verification (defer heavy builds; keep `operads/lean4/` standalone `lean`-only).
- Any upstream contract in `anomalon@98fca6e` vs `pfp@7f3eb7d` reveals a semantic conflict not yet captured in `00_source_map_and_reconciliation.md`.
- Any Day 3–6 sibling seam (`eis/`, `actors/`, `workflows/`, `pciv/`, `institutions/`) requires structural changes beyond a thin interface contract.

---

## 4. Claim Discipline Summary

1. **What this plan supports:** Concrete daily milestones, exact target symbols, pinned sources, and executable falsifiers for advancing `experiments/pfp/operads/` from `v0.0` to `v1.0RC` across Days 2–7.
2. **What it does not support:** Completion of any Day 2–7 item (`OP-18`–`OP-21` remain `OPEN`) or authorization to modify files before human approval.
3. **Narrowest defensible claim:** Specifies the non-overlapping execution blueprint and exit gates required to evaluate each candidate step toward `v1.0RC`.
4. **Next step needed:** Human approval of this 7-day plan (and Decision **D-01** in [`00_master_pfp_migration_plan.md`](00_master_pfp_migration_plan.md)) before executing Day 2.
