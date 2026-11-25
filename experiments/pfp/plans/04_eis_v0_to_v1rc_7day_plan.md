# Detailed 7-Day Plan: `experiments/pfp/eis/` `v0.0` -> `v1.0RC`

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** `PROPOSED` (awaiting human review — no execution started).  
**Terms (`holds_on`):** Maps all 11 progressive levels of [`009_oeeis/levels/README.md`](../../../education/9_omega_engine_documentation/009_oeeis/levels/README.md) (`Level 00`–`Level 10`) and the 5 mutation test gaps (`GAP-MUT-01`–`GAP-MUT-05`) into daily verifiable deliverables under `experiments/pfp/eis/`. Every daily step closes only when standalone `lean` (`4.33.0`), zero-float Python `unittest`, offline Rust `cargo test` + `clippy`, and `parity_vectors.json` parity pass.

---

## 1. Seven-Day Progression (`v0.0` -> `v1.0RC`)

### Day 1 — `v0.0` Core Kernel Baseline (`experiments/pfp/eis/`)
- **Objective:** Launch the 8-seat `/swarm` (upon human approval) to build the foundational tri-language EIS kernel and documentation under `experiments/pfp/eis/`.
- **Deliverables:**
  - Folder structure: `paper.md`, `paper_claim_ledger.md`, `README.md`, `docs/{00_source_map_and_reconciliation.md, 01_architecture_v0.md, 02_roadmap_v0_to_v1rc.md}`, `lean4/PfpEis.lean`, `code/pfp_eis/`, `code/tests/`, `code/rust/`.
  - Lean `4.33.0` (`import Init` only): closed `InnateBarrierClass` (12), `AntiSkillFailureClass` (12), `ImmuneRole` (7), non-empty Thymus negative selection, Two-Signal activation & `TWO_SIGNAL_COLLAPSE` guard, candidate `FINDING`-only scope, exact rational Treg non-self-suspension, non-transplant human terms boundary, and `AuthorityEffect.none`.
  - Zero-float Python (`Fraction`/`int`) + zero-dep offline Rust (`Ratio { num: i64, den: u64 }`, `#![forbid(unsafe_code)]`) passing shared `parity_vectors.json`.
  - Complete `paper.md` + `paper_claim_ledger.md` (`EIS-01`–`EIS-NN`) verified by all 6 independent verifier gates.
- **Falsifier / Exit Check:** Standalone `lean` (`0` `sorry`/custom axioms), Python `unittest` + zero-float AST scan, Rust `cargo test --offline` + `clippy` + zero-`f32`/`f64` scan, and byte-identical `parity_vectors.json`.

### Day 2 — Normalization, Trojan Source Defense & Self-Panel Diversity (Levels 02–03)
- **Primary Sources:** `anomalon@98fca6ef:omega_engine_epistemic_immune_system/domain/normalize.py`, `omega_epistemic_immune_system/src/{normalization.rs,thymus.rs}`, `oeeis_notes.md`, `oeeis_anti_skills_and_mutation_gaps.md` (`GAP-MUT-03`, `ANTI-NFKC-CONFUSABLE-TRAP`).
- **Deliverables:**
  - Strict NFC canonicalization + explicit `MANUAL_CONFUSABLES` table + scanner covering all bidi/isolate Trojan Source controls (`U+202A..U+202E`, `U+2066..U+2069`), matching Python and Rust parity vectors.
  - `FixturePolarityMap` enforcing explicit `must_match` defect pairs and `must_not_match` near-miss controls before any detector enters Thymus screening (`F-FIX-01`, `F-FIX-02`).
  - Sealed `SelfPanel` with synthetic trailer stripping (`-- index ... hash_mod_...`), explicit `distinct_base_contents()` metric, and `EMPTY_SELF_PANEL` / `INSUFFICIENT_PANEL_DIVERSITY` refusals.
- **Falsifier / Exit Check:** A panel built from `1,000` copies of `40` distinct texts with different trailers reports `distinct_base_contents == 40` and fails a `>= 100` diversity floor; `U+2066` isolate injection is caught identically in Python and Rust.

### Day 3 — Two-Signal Single Table & Independent Observation Support Graph (Levels 04–05)
- **Primary Sources:** `anomalon@98fca6ef:omega_engine_epistemic_immune_system/tests/unit/{test_two_signal_single_table.py, test_activation_independence_witness.py}`, `omega_epistemic_immune_system/src/{danger_gate.rs,signal_gate.rs,independence.rs}`.
- **Deliverables:**
  - Full two-signal truth table distinguishing `(external_terms, detector_match, independent_danger, not_anergic)` with explicit `TWO_SIGNAL_COLLAPSE` refusal when Signal 2 references Signal 1 or model output.
  - Host correlation-key graph (`causal_event`, `model_lineage`, `scaffold`, `inheritance_subtree`) computing exact maximum independent set support (`ObservationSupportPolicy`, floor `>= 3`).
  - Lean `4.33.0` theorem proving correlated duplicates (same correlation key) contribute `<= 1` independent observation regardless of repetition count.
- **Falsifier / Exit Check:** Replicating `3` correlated findings under one correlation key yields `independent_support == 1 < 3` and refuses provisional promotion (`F-SUPPORT-01..04`).

### Day 4 — Exact Rational Clonal Selection, Allosteric Quorum & Reversible Anergy (Levels 07–08)
- **Primary Sources:** `pfp@7f3eb7d1:eis/domain/{allostery.py,clonal_selection.py,anergy.py,treg.py}`, `anomalon@98fca6ef:omega_engine_epistemic_immune_system/tests/integration/test_native_allostery_clonal_golden.py`, `omega_epistemic_immune_system/src/{allostery.rs,clonal_selection.rs,regulation.rs}`.
- **Deliverables:**
  - Versioned mutant generator where every derived mutant is initialized strictly as `AntiSkillStatus.PROPOSED` (never `Candidate` or `TermsBound`, `F-IMMUNE-01`/`F-IMMUNE-08`).
  - Exact rational clonal affinity scoring (`Fraction` / `Ratio`, zero floats) and somatic decay.
  - Allosteric quorum gate (`k >= 2` distinct non-correlated detectors) preventing single-detector lockdown.
  - Non-mutating `TregSupervisor` emitting deterministic `AnergyProposal` records (`AuthorityEffect: None`) to an external epoch queue (`F-BIO-06`).
- **Falsifier / Exit Check:** Single-detector high-score trigger cannot trip quorum `k >= 2`; Treg review emits `AnergyProposal` without mutating `AntiSkillSpec.status` in place; clonal mutant attempting `status="ACTIVE"` refuses at construction.

### Day 5 — Innate Pharmacy Catalog, Role Partition & `operads/` `ImmuneScreenPort` Wiring (Levels 00–01 & 06)
- **Primary Sources:** `pfp@7f3eb7d1:eis/domain/{pharmacy_catalog.py,pharmacy_models.py,provisional_promotion.py,ports.py}`, `anomalon@98fca6ef:omega_epistemic_immune_system/tests/unit/{test_pharmacy_role_partition.py,test_pharmacy_antibody_id_validation.py}`, `pfp_immune/src/lib.rs`, `pfp_core/{immune_host.py,immunity.py}`.
- **Deliverables:**
  - Curated `pharmacy_catalog` schema validator enforcing strict ID grammar, 7-role separation (zero repair hints allowed inside `Spec`, `ExternalDecision`, `Registry`, or `Hit`), and `CLEAN_REPORT_IS_NOT_TERMS` (`F-BIO-07`).
  - Provisional custody queue (`Provisional` arms Signal 1 for `FINDING` only; `HOLD` and `REFUSE` require external human terms, `F-CUSTODY-01`).
  - Exact `pfp_immune` JSON `decide` wire parity (`WireRational { num, den }` + `DecideInput`/`DecideOutput`) and live fail-closed `ImmuneScreenPort` integration test callable from [`experiments/pfp/operads/`](../operads/README.md).
- **Falsifier / Exit Check:** Injecting an adjunct repair field into a `Hit` or `ExternalDecision` fails validation; `Provisional` detector attempting `REFUSE` is downgraded/refused; `operads/` calling an unavailable `ImmuneScreenPort` halts fail-closed (`DETECTOR_UNAVAILABLE`).

### Day 6 — Authenticated Human Terms Boundary, Host Health & Bounded Telemetry Fences (Levels 09–10)
- **Primary Sources:** `pfp@7f3eb7d1:eis/domain/external_admission.py`, `anomalon@98fca6ef:omega_engine_epistemic_immune_system/domain/host_health.py`, `anomalon@98fca6ef:omega_engine_epistemic_immune_system/tests/unit/test_activation_receipt_transplant.py`, `omega_epistemic_immune_system/src/{authorization_envelope.rs,host_health.rs}`.
- **Deliverables:**
  - `HumanTermsDecision` envelope binding exact canonical SHA-256 of rule bytes, target scope, and expiry/revocation state (`F-CUSTODY-02`), refusing transplanted receipts across altered bytes (`RECEIPT_TRANSPLANT_REFUSED`).
  - `host_health` fail-closed outage handling (`ab_checker_outage_is_not_certificate_refutation`: checker outage returns `CHECKER_UNAVAILABLE`, never `PASSED` and never false `REFUTED`).
  - Four-party authorship receipts (`problem`, `carrier`, `candidate`, `verifier` per `ANTI-UNFENCED-GROUND`) and explicit `RESEARCH_HOLD` (`AuthorityEffect: None`) fence on bounded topological telemetry (`PH_0`/`PH_1` barcodes).
- **Falsifier / Exit Check:** Modifying one byte of a rule pattern invalidates its attached `HumanTermsDecision` receipt; simulated host-checker outage returns `CHECKER_UNAVAILABLE` rather than a pass or falsification.

### Day 7 — `v1.0RC` Hardening, Mutation Gap Verification & Human Sign-Off ADR
- **Deliverables:**
  - Single offline replay script (`experiments/pfp/eis/code/tests/run_v1rc_replay.py`) executing:
    1. Standalone `lean` (`4.33.0`) + axiom/sorry/Mathlib audit across all `eis/lean4/*.lean` modules.
    2. Python `unittest` suite + AST zero-float / zero-assert / zero-legacy-import scan.
    3. Standalone Rust `cargo test --offline` + `cargo clippy --offline -- -D warnings` + zero-`f32`/`f64` scan.
    4. Mutation-gap verification suite covering `GAP-MUT-01..05` (two-sided branch mutations, edge-key sort permutation tests, Kleene 3-valued logic checks, isolate controls, reduced-rational wire receipts).
    5. Full `parity_vectors.json` verification and claim-hygiene / relative-link check across `experiments/pfp/eis/`.
  - Final synced `experiments/pfp/eis/{README.md, paper.md, paper_claim_ledger.md}`.
  - `experiments/pfp/eis/docs/03_v1rc_signoff_adr.md` (`AuthorityEffect: None`) listing exact candidate modules for human author decision on post-Day-7 graduation into `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/`.
- **Falsifier / Exit Check:** Double-run offline replay passes deterministically with zero warnings, zero floats, zero `sorry`/custom Lean axioms, and clean `git status` outside `experiments/pfp/`.

---

## 2. Hard Promotion Gates & Re-Plan Triggers

- **Zero promotion before human review:** Nothing leaves `experiments/pfp/eis/` into `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/Cargo.toml` without explicit human ADR sign-off.
- **Re-plan triggers during execution:**
  1. Active `lake`/`cargo` build contention on the host (keep `eis/lean4/` standalone `lean`-only; verify `Get-Process cargo,rustc` idle before offline Rust tests).
  2. Unresolved schema discrepancy between `anomalon@98fca6ef:omega_epistemic_immune_system` and `pfp_immune` wire JSON that affects `ImmuneScreenPort`.
  3. Any discovery in `anomalon@98fca6ef:omega_engine_epistemic_immune_system/tests/` (`+12` tests not present in `pfp@7f3eb7d1:eis/`) revealing an unlogged defect not covered above.

---

## 3. Claim Discipline Summary

1. **What this plan supports:** A staged 7-day execution roadmap mapping Levels `00`–`10` of `009_oeeis/` and pinned PFP/Anomalon EIS sources into verifiable Lean, Python, and Rust milestones under `experiments/pfp/eis/`.
2. **What it does not support:** Completion of Day 1–7 deliverables, live execution of any EIS code/proof, or biological/general-AI safety claims.
3. **Narrowest defensible claim:** Defines the proposed Day-1 to Day-7 implementation sequence, falsifiers, and exit gates for `experiments/pfp/eis/` `v0.0 -> v1.0RC` pending human approval.
4. **Next step needed:** Human approval of [`03_eis_v0_migration_plan.md`](03_eis_v0_migration_plan.md) checkpoints **E-01**–**E-05** and this 7-day schedule before creating `experiments/pfp/eis/` files or launching the `/swarm`.
