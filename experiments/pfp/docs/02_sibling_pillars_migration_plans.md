# Sibling Pillars Migration Plans (`eis/`, `pciv/`, `actors/`, `institutions/`, `workflows/`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** `PROPOSED` (awaiting human review — no execution started).  
**Terms (`holds_on`):** Each pillar starts as a clean reconstruction under `experiments/pfp/<pillar>/` using the same layout as `operads/` (`README.md`, `paper.md`, `paper_claim_ledger.md`, `docs/`, `lean4/`, `code/`, `code/tests/`, `code/rust/`), with zero floats, standalone `import Init` Lean `4.33.0`, zero-dep offline Rust, and strict `AuthorityEffect: None`.

---

## 1. Pillar 1 — `experiments/pfp/eis/` (Epistemic Immune System)

- **Current State:** [`../eis/README.md`](../eis/README.md) placeholder only.
- **Pinned Sources:**
  - `proposal_fidelity_protocol_pfp@7f3eb7d1:eis/` (272 files, incl. `eis/domain/*.py`: `allostery.py`, `anergy.py`, `clonal_selection.py`, `danger_gate.py`, `danger_signals.py`, `guard_activation.py`, `pharmacy_catalog.py`, `provisional_promotion.py`, `retired_antibodies.py`, `thymus.py`, `treg.py`).
  - `anomalon@98fca6ef:omega_engine_epistemic_immune_system/` + Rust crates `pfp_immune` and `omega_epistemic_immune_system`.
  - `pfp@7f3eb7d1:pfp_core/{immune_host.py,immunity.py}` and local docs [`009_oeeis`](../../../education/9_omega_engine_documentation/009_oeeis/README.md).
- **`v0.0` Core Slice:**
  1. Closed immune domain types (`Antibody`, `AntiSkill`, `FailureClass`, `Severity` `P0`–`P3`, `HitDisposition`, `AuthorityLevel` `BLOCKING_GATE | DIAGNOSTIC_ONLY`).
  2. **Sealed-panel thymus negative selection** (`thymus`): every candidate detector must pass a sealed benign control panel with zero false positives before activation; self-reactive candidates are refused (`THYMUS_SELF_REACTIVE`).
  3. **Two-signal danger gate** (`danger_gate`): blocks lockdown/escalation unless both a syntactic pattern signal and an independent damage/danger signal are present.
  4. **Allosteric quorum gate** (`allostery`): requires `k >= 2` independent detectors before escalation so one noisy detector cannot lock down a workflow.
  5. **Fail-closed `ImmuneScreenPort`** exported to `experiments/pfp/operads/`.
- **`v1.0RC` Targets:** Exact-rational clonal affinity maturation (`clonal_selection` + `anergy` + somatic decay without floats), `pharmacy_catalog` schema reconciliation, full `Treg` receipt chains integrated with `operads/`, and Lean `4.33.0` proofs of two-signal soundness, thymus non-self invariance, and zero silent fallback when an immune host is absent.
- **Key Falsifiers:** Missing/crashing detector returns `DETECTOR_UNAVAILABLE`/`DETECTOR_FAILED`; single-signal trigger without danger evidence cannot fire lockdown; self-reactive antibody failing one benign control is rejected.
- **Open Question:** Confirm whether `pfp_immune` (Rust) or `omega_epistemic_immune_system` (Rust) is primary when their error enums differ.

---

## 2. Pillar 2 — `experiments/pfp/pciv/` (Prompt Civilization)

- **Current State:** [`../pciv/README.md`](../pciv/README.md) placeholder only.
- **Pinned Sources:**
  - `proposal_fidelity_protocol_pfp@7f3eb7d1:pciv/` (143 files, incl. `pciv/domain/{causal_witness.py,elenchus.py,lamarckian.py,models.py,ports.py,society.py}`, `intelligence_metabolism/`, `prompt_ecology/`).
  - `anomalon@98fca6ef:omega_engine_prompt_civilization/` + Rust crate `omega_prompt_civilization`.
  - `pfp@7f3eb7d1:pfp_core/{civilization.py,caller_feedback.py}` and local docs [`010_oepciv`](../../../education/9_omega_engine_documentation/010_oepciv/README.md).
- **`v0.0` Core Slice:**
  1. Content-addressed **Lineage DAG** (`PromptLineageNode`, `GenerationId`, parent digests, mutation kind) enforcing acyclic ancestry and non-mutability of prior generations.
  2. **`PROPOSED`-only candidate envelope** for mutated prompts, skills, and anti-skills: zero self-promotion (`AUTHORITY_VIOLATION` if a candidate asserts `ADMITTED`/`PROMOTED`).
  3. **Held-out merge gate**: exact rational scoring (`Fraction` / `Ratio`) requiring held-out pass + non-regression on prior controls before emitting a reviewable promotion packet.
  4. **Negative-result register ("cemetery")**: append-only witness record of abandoned mutations + killing counterexample so rejected paths are not silently re-proposed.
- **`v1.0RC` Targets:** Multi-round elenchus / hypothesis-tree tracking, `intelligence_metabolism` source-digestion receipts, direct handoff of validated `PROPOSED` skill ops into `operads/` inventory checks, and Lean `4.33.0` proofs of lineage acyclicity and `PROPOSED`-only candidate containment.
- **Key Falsifiers:** Cyclic lineage graph refuses (`CYCLE_DETECTED`); candidate improving training score while regressing held-out control is rejected; self-promoted candidate fails with `AUTHORITY_VIOLATION`.
- **Open Question:** Confirm whether `pciv/` should ingest existing combined runs in [`experiments/pfp/pfp_data/`](../pfp_data/owe_200.md) as its initial v0.0 replay corpus.

---

## 3. Pillar 3 — `experiments/pfp/actors/` (Swarm Roles, Personas & Capability Slices)

- **Current State:** [`../actors/README.md`](../actors/README.md) placeholder only.
- **Pinned Sources:**
  - `anomalon@98fca6ef:omega_engine_woland/` (runtime, `eis_runtime.py`, `program_profiles/`, `replay.py`, `domain/`, note: `the_master_and_margarita/` lore must stay strictly separated from generic core).
  - `proposal_fidelity_protocol_pfp@7f3eb7d1:{.agents,.claude,.codex,.grok,_ic}` and `operads/skill_operad/yaml/operad_types/01_capabilities_and_lifecycle.yaml`.
  - Local docs [`011_oewoland`](../../../education/9_omega_engine_documentation/011_oewoland/README.md) and [`012_oecogops`](../../../education/9_omega_engine_documentation/012_oecogops/README.md).
- **`v0.0` Core Slice:**
  1. **Generic base actor runtime contract** (`ActorSeat`, `RoleTier`, `NarrowingSpecialization`): core runtime stays strictly domain-generic with zero character lore or hidden branching (`base-swarm-inward-purity`).
  2. **Non-empty 4-wing `AgentSlice` manifests** (`TECHNE`, `PANEPISTIMION`, `OOUTWIRE`, `THANATOS`) mapping concrete seats to licensed `C_10` colours, permitted polarities, and operation IDs (replacing legacy empty `{"agents": {}}`).
  3. **Seat isolation & cross-wing orthogonality**: author seats cannot self-verify or hold `THANATOS` veto bypasses; review compositions require at least two distinct wings.
  4. **Strict `Terms` and budget accounting** per seat turn (no reset on retry; exact integer/rational token/call counters).
- **`v1.0RC` Targets:** Declared narrowing-only specialization checker (prohibiting specializations from widening base seat permissions or bypassing `operads/` slice confinement), replayable seat-cover receipts, and Lean `4.33.0` proofs of specialization narrowing monotonicity (`subslice ⊆ base_slice`) and separation of author/verifier duties.
- **Key Falsifiers:** Specialization adding an unlicensed op or colour fails (`SLICE_WIDENING_REFUSED`); author-only composition lacking an orthogonal verifier wing fails review gate; lore tokens in core modules fail static purity check.
- **Open Question:** Confirm exact seat taxonomy (e.g., 4-wing generic roles vs Woland 22-seat profile as a strictly isolated specialization table under `actors/profiles/`).

---

## 4. Pillar 4 — `experiments/pfp/institutions/` (Councils, Norms & Human Promotion Firewall)

- **Current State:** [`../institutions/README.md`](../institutions/README.md) placeholder only.
- **Pinned Sources:**
  - `proposal_fidelity_protocol_pfp@7f3eb7d1:governance/` (368 files, incl. `policy.json`, `baseline.json`, `governance/tools/{checker.py,evidence.py,metrics.py,mutation.py}`).
  - Existing Omega Codex research experiments: [`experiments/institutional_dark_age/`](../../institutional_dark_age/README.md) and [`experiments/institutional_knowledge_transfer/`](../../institutional_knowledge_transfer/README.md).
  - Local docs [`013_oegov`](../../../education/9_omega_engine_documentation/013_oegov/README.md).
- **`v0.0` Core Slice:**
  1. **Council & Deliberation Packet Schema** consuming `DeliberationReceipt` chains from `operads/` and `workflows/` (`AuthorityEffect: "None"`).
  2. **Human Promotion Firewall**: machine-checkable state machine (`PROPOSED -> REVIEW_READY -> [HUMAN_SIGNED_OFF -> PROMOTED]`) that refuses any non-human or missing-signature transition to `PROMOTED` (`HUMAN_CONSENT_REQUIRED`).
  3. **Quorum & Anti-Capture Checks**: minimum independent seat count, distinct wing representation, and echo-chamber / identical-witness detection across council votes.
  4. **Knowledge-Transfer Custody Check**: receiver reconstruction packet verified against source digests before cross-institution handoff.
- **`v1.0RC` Targets:** Full council agenda/minutes deterministic formatter, `governance/tools` mutation/evidence parity checks ported zero-float, and Lean `4.33.0` proofs of firewall reachability (no automated transition can reach `PROMOTED` without an explicit human attestation token).
- **Key Falsifiers:** Any bot/agent receipt claiming `PROMOTED` refuses (`AUTHORITY_VIOLATION` / `HUMAN_CONSENT_REQUIRED`); duplicated witness digests across seats to fake quorum are rejected.
- **Open Question:** Confirm canonical human attestation envelope format for `HUMAN_CONSENT_REQUIRED` (detached signature/digest vs git-committed author sign-off record).

---

## 5. Pillar 5 — `experiments/pfp/workflows/` (Bounded Execution Graphs, DDC Tapes & Replay Ledgers)

- **Current State:** [`../workflows/README.md`](../workflows/README.md) placeholder only.
- **Pinned Sources:**
  - `proposal_fidelity_protocol_pfp@7f3eb7d1:workflows/` (13,155 files across `wf01`–`wf57`).
  - `proposal_fidelity_protocol_pfp@7f3eb7d1:pfp_core/` (`funnel_v1rc.py`, `outer_loop_v1rc.py`, `release_surface_v1rc.py`, `sequential_ablation_v1rc.py`, `operad_ledger.py`, `operad_pipe.py`, `workflow_families/`).
  - `proposal_fidelity_protocol_pfp@7f3eb7d1:lean4/` (20 files: `AxiomCensus.lean`, `FidelityAdequacy.lean`, `FunnelCompressionClosure.lean`, `LiftPatchSemantics.lean`, `OperationTreeFold.lean`, `PrimitiveDifference.lean`, `RemainingClaimClosure.lean`, `SLevel.lean`, `ShadowBoundary.lean`, `Sweeper.lean`, `TowerZeta.lean`, `TypedPacketShadow.lean`, `axiom_report.txt`).
  - Local docs [`004_oepfp`](../../../education/9_omega_engine_documentation/004_oepfp/README.md) and [`019_oeops`](../../../education/9_omega_engine_documentation/019_oeops/README.md).

### Mandatory First Step: Three-Tier Triage of `wf01`–`wf57` (Zero Bulk-Copy)

Because `pfp@7f3eb7d1:workflows/` contains 13,155 files (including large historical run outputs), `workflows/` begins with a read-only catalog classifying all 57 workflows into three tiers:
- **Tier A — Core Protocol Primitives (reconstruct first in `v0.0`):**
  `wf01_typed_answer`, `wf07_typed_refusal`, `wf09_bounded_check_and_repair`, `wf14_immune_failure_classification`, `wf29_checker_synthesis_scored_by_mutation_kill_rate`, `wf32_claim_scoped_receipt`, `wf39_authority_firewall_gate`, `wf40_restart_boundary_after_exhausted_repair`, `wf41_detector_adequacy_and_two_signal_admission` (renamed to `terms` framing), `wf43_gate_honesty_and_answer_free_leak_audit`, `wf48_commit_reveal_with_a_hostile_mutation_gate`, `wf50_repo_hygiene`, `wf55_failure_ledger_with_trial_gated_rules`, `wf56_host_run_operad_candidates`, `wf57_host_tested_patch_repair`.
- **Tier B — Mechanism, Formal & Benchmark Workflows (selective `v1.0RC` extraction):**
  `wf02`–`wf06`, `wf08`, `wf10`–`wf13`, `wf15`–`wf28`, `wf30`–`wf31`, `wf33`–`wf38`, `wf42`, `wf44`–`wf47`, `wf49`, `wf51`–`wf54`.
- **Tier C — Ephemeral Historical Runs / Logs (NEVER copied):** Raw provider logs, duplicate snapshots, and unverified intermediate outputs remain pinned by SHA only in `workflows/docs/00_wf_triage_ledger.md`.

### `v0.0` & `v1.0RC` Targets
- **`v0.0` Core Slice:**
  1. **Append-only hash-chained ledger** (`operad_ledger`) recording head commitment `(total_entries, last_entry_digest)` and failing closed on tail truncation or digest mismatch.
  2. **8-letter DDC execution tape** (`E, R, C, I, Λ, D, M, T`) consuming Rust-owned `OperadPlan` steps from `operads/`.
  3. **Bounded repair & fuel controller** (`wf09`, `wf33`, `wf40`): monotone budget decrement with explicit halt on exhausted fuel (no silent reset).
  4. **Frozen-candidate binding & commit-reveal custody** (`wf32`, `wf48`): every verifier/judge verdict binds to the exact SHA-256 of the frozen candidate bytes and isolated answer packet.
- **`v1.0RC` Targets:** Core-only Lean `4.33.0` reconstructions of `FidelityAdequacy`, `LiftPatchSemantics`, `TypedPacketShadow`, `FunnelCompressionClosure`, and `OperationTreeFold`, plus unified `outer_loop_v1rc` / `release_surface_v1rc` offline harness.
- **Key Falsifiers:** Tail-truncating any receipt log fails verification; mutating candidate bytes invalidates verdict binding; exhausting fuel halts without extra dispatch; Tier-B/C raw run blobs never appear in `experiments/pfp/workflows/`.
- **Open Question:** Confirm the Tier-A list above (15 priority workflows) before authoring `workflows/docs/00_wf_triage_ledger.md`.

---

## 6. Cross-Pillar Sequence Options

- **Option 1 (Sequential Depth, Recommended):** Complete [`01_operads_v0_to_v1rc_7day_plan.md`](01_operads_v0_to_v1rc_7day_plan.md) first (which also stands up minimal v0.0 interface stubs for `eis`, `actors`, `workflows`, `pciv`, `institutions` on Days 3–6), then promote each sibling pillar from stub to full `v0.0` -> `v1.0RC` in order: `eis/` -> `workflows/` -> `actors/` -> `pciv/` -> `institutions/`.
- **Option 2 (Parallel Pillars):** Run dedicated swarms per sibling pillar after `operads/` Day 4 freezes `operad_canon.json` and `AgentSlice` manifests.

---

## 7. Claim Discipline Summary

1. **What this document supports:** Complete source-grounded migration plans (`v0.0` + `v1.0RC` scopes, pinned upstream subtrees, interface boundaries, falsifiers, and open decisions) for all five sibling pillars under `experiments/pfp/`.
2. **What it does not support:** Implementation or verification of any file under `eis/`, `pciv/`, `actors/`, `institutions/`, or `workflows/` (all five currently hold placeholder `README.md`s only).
3. **Narrowest defensible claim:** Defines the candidate architecture, 57-workflow triage strategy, and explicit human questions needed before starting sibling-pillar implementation.
4. **Next step needed:** Human review of the `wf01`–`wf57` Tier-A selection, `eis/` Rust crate preference, and sequencing choice (**Option 1** vs **Option 2**).
