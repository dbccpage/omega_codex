# Docs monograph

One file. Each section is a source file from `docs/`, unchanged. README first, then the numbered notes, then the remaining notes. AuthorityEffect: None.

<!-- source: README.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Proposal Fidelity Protocol (PFP) & Symbol Game Reference Documentation"
kind: documentation-hub
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical-navigation
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp
  - engine/crates_rs/core_symbol_game
  - engine/crates_rs/core_symbol_game_runtime
last_verified: 2026-10-20
verification_scope: every file in docs/ indexed and its paths, names and counts checked against source at c419cc6beb; no commands or tests run for the index
---

# Proposal Fidelity Protocol (PFP) & Symbol Game Reference Manuals

**Status:** Canonical Documentation Hub  
**AuthorityEffect:** `None`  
**Governing Standard:** Examiner Theoretical Minimum & Claim Hygiene Rule  

This directory contains reference manuals, architectural specifications, filtration ledgers, and data type profiles for the **Proposal Fidelity Protocol (PFP)** and the **Symbol Game**. Numbered chapters provide a reading route; a chapter's reference status is separate from evidence that its described runtime has been executed.

## Choose a reading route

**Beginner:** read the [finite-QM workflow walkthrough](23_finite_qm_workflow_walkthrough.md), then work the [certificate lesson](../levels/level_finite_qm_certificate_walkthrough.md). You need signed arithmetic and a shell for preparation; the lesson introduces the required matrix notation. Preparation is offline and does not check a certificate.

**Experienced researcher or implementer:** inspect the [prompt, stages and mode](../../../workflows/wf20_derivation_loop_with_lift_grants/pilots/finite_qm_prompt/stages_and_mode.md), then the actual [prompt template](../../../../pfp/infrastructure/yaml/prompts/finite_qm/prompt_template.yaml), [workflow](../../../../pfp/infrastructure/yaml/prompts/finite_qm/workflow.yaml) and [mode](../../../../pfp/infrastructure/yaml/prompts/finite_qm/mode.yaml). Read the [digest profiles](01_digest_and_canonical_serialization.md) before implementing a new packet producer.

Keep three counts separate: the finite-QM research workflow names **six stages** (P0 to P5 in `workflow.yaml`), the existing public runtime exposes **eleven numbered stages** (`public_stage_count: 11` in [controller.yaml](../../../../pfp/infrastructure/yaml/stages/controller.yaml); model stages 2, 3, 4, 6 and 11, host stages 1, 5, 7, 8, 9 and 10), and the [levels catalogue](../levels/README.md) contains **101 numbered curriculum specifications** (101 files whose names match `level_<digits>_`, rechecked 2026-10-22; the directory also holds other unnumbered pages). A curriculum row is not evidence of an implemented runtime stage. P1 and P3 request preparation and candidate checking are connected. The six-stage workflow also includes research instructions and has no new automatic full live runner.

## One digit, three lists

A learner meets the digit 3 in three places. Each place is a different list.

A **research stage** is a named step in the finite-QM file `workflow.yaml`. The names run from P0 through P5. **P3** means `P3_REPAIR`: prepare a new request and submit a complete replacement certificate.

A **public runtime stage** is a numbered step in `controller.yaml`. There are eleven. Stage **3** is named `audit`. Its executor is `model`.

A **curriculum specification** is a teaching page. The file `level_03_abstract_simplices.md` is one of 101 numbered pages, from `level_00` through `level_100`.

Work the digit before the general rule. Public stage 3 audits a candidate. Research label P3 asks for a repaired certificate. Page level 03 teaches a lesson.

**Check.** A summary says, "The runtime has six stages, because the workflow lists P0 to P5." That summary fails. The workflow list has six research names. The public controller declares `public_stage_count: 11`.

### Spoken segment

About 45 seconds. One idea: the digit 3 names three lists. No screen is required.

"Public stage three is the audit turn. Research label P three is a repair request. Say P three as the letter P and the word three. The lesson file level zero three is a page about abstract simplices. Here is the check. If someone says the runtime has six stages because the research list has six names, the answer is no. The public runtime has eleven stages."

### Video beats

Worked example: the digit 3. The narration is the spoken segment, split across cards.

| Time | On screen | Narration |
| --- | --- | --- |
| 00:00 | digit 3 | A learner meets the digit 3 in three places. |
| 00:08 | public stage 3: audit | Public stage three is the audit turn. |
| 00:18 | P3: repair request | Research label P three is a repair request. |
| 00:28 | level 03: lesson page | The lesson file level zero three is a page about abstract simplices. |
| 00:38 | six names, eleven stages | If someone says the runtime has six stages because the research list has six names, the answer is no. The public runtime has eleven stages. |

---

## Rechecked figures (2026-10-22)

AuthorityEffect: None. Pin `305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d`. The 2026-10-20 pass below is kept. Three index figures were counted again against committed source. `last_verified` in the header stays 2026-10-20 because the rest of the index was not revalidated line by line.

| Figure | Written on 2026-10-20 | Committed source on 2026-10-22 |
| --- | --- | --- |
| Operad catalog `entries` | 584 | 744, equal to the sum of the twelve `coverage.counts` |
| `runtime_actions!` | 149 actions, 56 adapters | 150 actions, 57 adapters; the added row is `f2` / `classify_gauge_board` |
| Numbered level pages | 101 | 101 files named `level_<digits>_`; 128 markdown files sit in `levels/` |

`public_stage_count` is still 11. The research workflow is still P0 through P5. The mode still allows two attempts and lists the same six technique ids. Packet sealing is still NFC, then the marker `core-canonical-v1`, then SHA-256. `jcs.rs` remains a separate RFC 8785 module. Doc 16's typed-capability link now points at `operads/contracts/typed_capabilities_v1.py`. The work-unit pin for `cochain.rs` matches committed blob `298c3b6de889046e380055e8c57807c0a98027a3d5a38f526957f53113b9acc4`. An uncommitted edit of that file was present in this worktree and does not match the pin.

## Source check of this directory (2026-10-20)

AuthorityEffect: None. Pin `c419cc6beb`. Each file below was read and its named paths, modules, commands and counts were checked against tracked source. Where a page described something no longer in code, it now says so in a dated note at the place it occurs; nothing was deleted. The main results:

| Result | Pages |
| --- | --- |
| Describes a former estate or retired code; now marked historical with current homes | [00](00_master_synthesis_and_cartography.md), [02](02_surviving_ideas_ledger.md), [04](04_symbol_game_architecture.md), [06](06_prompt_packet_stage_synthesis.md), [12](12_pr_review_and_verification_loop.md), [13](13_review_findings_and_pilot_runbook.md), [21](21_prompt_template_contracts_and_single_prompt_standard.md) |
| Object model mostly proposed (no matching classes) | [05](05_pfp_and_adversary_swarm_system_design.md), [07](07_sentinel_ai_integration.md) |
| Current and corrected in place (paths, counts, limits) | [01](01_digest_and_canonical_serialization.md), [03](03_context_extension_calculus_and_foundations.md), [08](08_native_rust_host_architecture.md), [09](09_runtime_actions_and_governor.md), [10](10_functional_metric_ownership.md), [11](11_mss_n_machine_wire_registry.md), [14](14_release_checklist.md), [15](15_comparative_tooling_and_external_repositories.md), both 16s, [17](17_runtime_ownership_and_replay.md), [20](../../../workflows/wf21_structural_prompt_rewriting/pilots/acsets_dpo_and_optional_backends.md), [22](../../../workflows/wf20_derivation_loop_with_lift_grants/pilots/finite_qm_prompt/stages_and_mode.md), [23](23_finite_qm_workflow_walkthrough.md) |
| Cites receipts and scripts that are not in the repository | [18](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/18_original_challenge_play.md) and [19](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/19_bounded_mechanism_sessions.md) (the 2026-10-16/17 `P*` campaigns); treat their ratios as unverified |
| Archived external text, scope note added | [deep research prompt](pfp_pciv_eis_llms_deep_research_prompt.md) |

Two files share the number 16. They are separate documents with different scopes and are listed as 16a and 16b in section 4; their filenames are unchanged.

## Current implementation and discoveries (2026-10-12)

Start with [current types, capabilities and lessons](16_current_types_and_learnings.md)
and the [practical play guide](../_how_to_play/13_practical_pfp_and_discovery.md).
These describe the consolidated application, bounded live/replay discoveries and
targeted failure learning. Older runbooks retain historical source references;
use the current guide for execution. No fixed pilot count is required.

[Adversary challenge play](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/18_original_challenge_play.md) composes the shared
workflow, PFP turns and original challenge judges for IDE/OpenRouter execution.
It records actual bounded outcomes and the scientific obligations still open.

[ACSets and DPO experiments](../../../workflows/wf21_structural_prompt_rewriting/pilots/acsets_dpo_and_optional_backends.md) add bounded
prompt/cochain controls, registered polygraph steps and one optional Julia/DSPy
demo each. They do not add default runtime dependencies or model-efficacy claims.

## 1. Core Protocols, Semiotics & Foundations

| Document | Semantic Role | Authority Status | Key Invariants |
|---|---|---|---|
| [`00_master_synthesis_and_cartography.md`](00_master_synthesis_and_cartography.md) | Estate Cartography | Canonical Monograph | 4-estate consolidation, Examiner theoretical minimum, and observer-quarantine rules. |
| [`01_digest_and_canonical_serialization.md`](01_digest_and_canonical_serialization.md) | Data Type Specification | Source-inspected Reference | PacketCodec's NFC/tagged `core-canonical-v1` bare SHA-256, separately framed `domain_digest`, and distinct JCS helpers. |
| [`02_surviving_ideas_ledger.md`](02_surviving_ideas_ledger.md) | Filtration Ledger | Canonical Ledger | Fail-closed filtration of candidate research ideas (`ADMIT`, `HOLD`, `USEFUL-BUT-UNSAFE`, `REFUSED`). |
| [`03_context_extension_calculus_and_foundations.md`](03_context_extension_calculus_and_foundations.md) | Foundations & Calculus Monograph | Canonical Spec | GDP-0 minimal difference, PFP within-context integrity ($R_1$), CEC 6-tuple $(C, C', \iota, \pi, \Delta_C, \mathcal{W})$ conservative extension ($R_2$), and three-tier protocol decomposition. |

---

## 2. System Architecture, Swarm Design & Semiotics

| Document | Semantic Role | Authority Status | Key Invariants |
|---|---|---|---|
| [`04_symbol_game_architecture.md`](04_symbol_game_architecture.md) | System Architecture & Repair | Authoritative Master | Finite packet boundary, deterministic mechanical verifiers, fail-closed terminalization, and the CEC-PFP-000 paper repair protocol. |
| [`05_pfp_and_adversary_swarm_system_design.md`](05_pfp_and_adversary_swarm_system_design.md) | Swarm System Design | Authoritative Master | Adversary Base Swarm runtime, 7-Act dialectic bouts, persona panel gates, and conclave invariants. |
| [`06_prompt_packet_stage_synthesis.md`](06_prompt_packet_stage_synthesis.md) | Architectural Semiotics | Authoritative Master | 4-axis separation of Prompt ($A_{\text{stimulus}}$), Packet ($P \in \mathcal{P}$), Stage ($S_n$), and Mode ($M_k$). |
| [`07_sentinel_ai_integration.md`](07_sentinel_ai_integration.md) | Product Integration | Authoritative Spec | Component mapping between `symbol_game` and `sentinel_ai`, API endpoints, and confidence decoders. |
| [`21_prompt_template_contracts_and_single_prompt_standard.md`](21_prompt_template_contracts_and_single_prompt_standard.md) | Single Prompt Standard & Containment | Specification & Monograph (implementation retired 2026-10-10) | $P \mapsto P^* \to \{p_i\}$ decomposition tree, containment cardinality law $\text{cardinality}(n) = 1 + \sum \text{cardinality}(c)$, generation invariance, and SPK-001 policy manifest. |

---

## 3. Host, Wire & Runtime Interfaces

| Document | Semantic Role | Authority Status | Key Invariants |
|---|---|---|---|
| [`08_native_rust_host_architecture.md`](08_native_rust_host_architecture.md) | Native Rust Reference | Supported Laboratory | Request/outcome envelopes, memory fences, and `evaluate_candidate` contracts in `core_symbol_game`. |
| [`09_runtime_actions_and_governor.md`](09_runtime_actions_and_governor.md) | Runtime Action Reference | Supported Laboratory | Engine actions, dispatch boundaries, and execution lifecycle; the `invoke` registry at pin `305b9690` declares 150 actions in 57 adapters, including `f2` / `classify_gauge_board` (full table in the page). |
| [`10_functional_metric_ownership.md`](10_functional_metric_ownership.md) | Metric Ownership | Authoritative Spec | Strict Rust ownership of $\Phi_1, \Gamma_2, \Xi$ exact rational metrics; Python facade delegation boundaries. |
| [`11_mss_n_machine_wire_registry.md`](11_mss_n_machine_wire_registry.md) | Machine Wire Registry | Specification Register (partly implemented) | Global opcodes vs. local child discriminators in the 38-glyph wire alphabet ($\Gamma_{38}$) for Levels 0–21; 18 of 42 constructors have semantic checks in `domain/tower/parser.py`. |

---

## 4. Verification Loops, Review & Tooling Discipline

| Document | Semantic Role | Authority Status | Key Invariants |
|---|---|---|---|
| [`12_pr_review_and_verification_loop.md`](12_pr_review_and_verification_loop.md) | PR Verification Loop & Prompts | Verification Spec (proposed loop) | 5-stage adversary specification, AB-01–07 (labels, not implemented antibodies), targeted test replay, `SwarmEvidenceEnvelopeV1` (written by `swarm_developer.py`), and Claude Code review prompts. |
| [`13_review_findings_and_pilot_runbook.md`](13_review_findings_and_pilot_runbook.md) | Review Findings & Runbook | Operational Runbook | Exact rational duality audit findings; the historical 50-demo command and the current PFP CLI subcommands over the 74-seed catalog. |
| [`14_release_checklist.md`](14_release_checklist.md) | Release Discipline | Operational Contract | Step-by-step preflight checklist for repository releases, secret scrubbing, and receipt-claim bindings. |
| [`15_comparative_tooling_and_external_repositories.md`](15_comparative_tooling_and_external_repositories.md) | Comparative Tooling Evaluation | Reference (unpinned) | Four-axis mapping and evaluation of 18 named external projects (Mathlib4, LeanDojo-v2, LeanCopilot, CivAgent, CatDock, CEO, AgentCiv, sharpen, AutoPrompt, gpt-prompt-engineer, TheBigPromptLibrary, DAIR guide, vLLM, SGLang, LLMLingua, RepE, llm-attacks, Prompt Guard); no commits pinned. |
| 16a [`16_current_types_and_learnings.md`](16_current_types_and_learnings.md) | Current PFP Interfaces & Learning | Source-grounded Reference | Typed prompts/stages/witnesses, conditional mode availability (15 of 20 modes have executors), six guidance kinds, a worked DEMO_07 check and applied bounded-run repairs. |
| 16b [`16_numbered_prompt_roles_and_po035_play.md`](16_numbered_prompt_roles_and_po035_play.md) | Empirical Prompt Contracts & Play | Experimental Reference | Numbered prompt roles (current registry v1.0.4), public workpads, calculation bindings and bounded PO035 failures. |

---

## 5. Runtime, Play, Experiments & Finite-QM Workflow

| Document | Semantic Role | Authority Status | Key Invariants |
|---|---|---|---|
| [`17_runtime_ownership_and_replay.md`](17_runtime_ownership_and_replay.md) | Runtime Ownership & Replay | Source-grounded Runbook | Current owners and commands for demos, matrices, numbered stages, PO035 loops, Paper 008 benchmark and the finite gauge workbench; historical replay profiles. |
| [`18_original_challenge_play.md`](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/18_original_challenge_play.md) | Original Challenge Play | Runbook with bounded observations | IDE and OpenRouter challenge play through PFP and the original judges; recorded paid attempts (87 replies, $0.03540475 known); untracked `P*` receipts flagged. |
| [`19_bounded_mechanism_sessions.md`](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/19_bounded_mechanism_sessions.md) | Mechanism Sessions | Runbook; later sections unverified | C006 ASSERT/CUT/LIFT_REQUEST/VERIFY sessions and paid runs; the 2026-10-16/17 C001-C020 `P*` campaign sections cite absent scripts, receipts and functions. |
| [`20_acsets_dpo_and_optional_backends.md`](../../../workflows/wf21_structural_prompt_rewriting/pilots/acsets_dpo_and_optional_backends.md) | ACSets & DPO Experiments | Offline Controls | Two 25-case rewriting pilots and one Julia and one DSPy optional demo (14 controls). |
| [`22_unified_pfp_v4_operad_workflow_and_hacks.md`](../../../workflows/wf20_derivation_loop_with_lift_grants/pilots/finite_qm_prompt/stages_and_mode.md) | Finite-QM Prompt, Stages & Mode | Source-grounded Reference | Six research stages P0–P5, one mode with six techniques and two attempts, 744-entry operad catalog (rechecked 2026-10-22). |
| [`23_finite_qm_workflow_walkthrough.md`](23_finite_qm_workflow_walkthrough.md) | Finite-QM Walkthrough | Instructional | Prepare, bind, check and repair one C4 certificate turn offline. |

---

## 6. Supporting Notes

| Document | Semantic Role | Authority Status | Key Invariants |
|---|---|---|---|
| [`thymus_screening_note.md`](thymus_screening_note.md) | Lean proof note | Proposal (archived Lean receipt) | Lemma C and OEEIS self-panel soundness in core Lean (`lean4/ThymusScreening.lean`, seven `#print axioms` targets). |
| [`pfp_pciv_eis_llms_deep_research_prompt.md`](pfp_pciv_eis_llms_deep_research_prompt.md) | Research prompt archive | Archived external text | Pass-one prompt, five verbatim external model outputs, and a maintained pass-one review with a second-pass prompt. |

---

## 7. Directory Governance Rules

1. **Authority Ceiling:** `AuthorityEffect: None.` Documentation, compiled checker results, and Lean proofs have their stated scopes; none alone grants external operational authority.
2. **Zero Forbidden Hype Verbs:** All documents adhere to `RULE[user_global]` and the forbidden-word list in the PR scope rule (`rl_pr_scope_and_branch_diff_audit.md`); evidence is framed with scoped claims (`supports`, `demonstrates in this toy setting`). Verbatim archived external text, such as the model outputs in the deep research prompt, is quoted, not adopted.
3. **No Redundant Facades:** Documents should correspond to an active, maintained subsystem. Where a page describes a retired subsystem, it is labelled historical in place rather than deleted. Merged documents consolidate redundant stubs and keep unified lineage under numerical prefixes.

- [Runtime ownership and historical replay](17_runtime_ownership_and_replay.md)
- [Adversary original challenge play](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/18_original_challenge_play.md)
- [Bounded mechanism sessions](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/19_bounded_mechanism_sessions.md)
- [ACSets and DPO experiments](../../../workflows/wf21_structural_prompt_rewriting/pilots/acsets_dpo_and_optional_backends.md)
- [Prompt template contracts & single prompt standard](21_prompt_template_contracts_and_single_prompt_standard.md)
- [Finite-QM prompt, stages and execution mode](../../../workflows/wf20_derivation_loop_with_lift_grants/pilots/finite_qm_prompt/stages_and_mode.md)
- [Finite-QM workflow walkthrough: prepare, derive, check and repair](23_finite_qm_workflow_walkthrough.md)

<!-- source: 00_master_synthesis_and_cartography.md -->

# 00. Master Synthesis & Navigational Cartography: Proposal Fidelity Protocol (PFP)

**Document Status:** Canonical Synthesis Monograph  
**AuthorityEffect:** `None`  
**Evaluation Perspective:** Swarm of `/panep-math-and-physics-prof` Structural Evaluators & Adversarial Epistemic Prosecutors  
**Governing Standard:** Examiner Theoretical Minimum & Claim Hygiene Rule  
**Estate (historical):** `ow/pfp_v0.2/`, no longer present; vocabulary file `packet_and_prompt.md`, no longer present. See the current-source orientation below.  
**Date:** 2026-10-04  

---

## Current-source orientation (2026-10-20)

AuthorityEffect: None. Source pin `c419cc6beb`. This monograph was written on 2026-10-04 for a former estate, `ow/pfp_v0.2/`, which no longer exists. Its four-estate map below is historical. Use this table to find the current home of each part; where no current home exists, the text below is a record of an earlier design.

| Historical name in this page | Current home at the pin | Status |
| --- | --- | --- |
| `000_pre_genesis/` | [`000_oepregen/`](../../000_oepregen/README.md) | Renamed strand. Its [results chapter](../../000_oepregen/03_results_and_arguments.md) lists seven statements and says only two (numbers 5 and 6) have proofs. |
| `02_mathematics/` | [`math/`](../math/README.md) in this strand | Present. |
| `03_packetization/` chapters | None found | Historical. No `03_packetization` directory is tracked. |
| `schemas/` | [`pfp/infrastructure/yaml/schemas/`](../../../../pfp/infrastructure/yaml/schemas/README.md) | Present; 13 schema files, `schema_register.yaml` and a README at the pin. |
| `fixtures/` | [`pfp/infrastructure/yaml/fixtures/`](../../../../pfp/infrastructure/yaml/fixtures/README.md) | Present; the Run F fixture is now `fix_run_f_long_horizon_task_packet.yaml`. |
| `packets/` (cycle balance) | [`pfp/infrastructure/yaml/cycle_balance/`](../../../../pfp/infrastructure/yaml/cycle_balance/README.md) | Present: wire, problem, candidate, verifier and receipt files. |
| `04_pfp_cec/` | No directory. Files with the same names (02, 03, 04, 12, 13) are in this `docs/` directory. | Historical directory. The other five names in the tree of section 5 (01, 06, 07, 09 and the two-digit duplicates) are not present under those names. |
| `packet_and_prompt.md` vocabulary | None found | Historical. Use [06](06_prompt_packet_stage_synthesis.md) and [16](16_current_types_and_learnings.md) for current vocabulary. |

Corrections to statements below, checked against current source:

1. **Antibodies AB-01 to AB-07.** No Python, Rust or YAML source at the pin defines `SemanticOvercompletion`, `StaleStateCertification`, `LocalValidGlobalInvalid` or the other four names. The pre-genesis strand's [named failure modes](../../000_oepregen/04_named_failure_modes.md) says these are labels for observed replies, "not a detector, a refusal code or an admitted antibody in the repository". Read the list in section 1 as labels.
2. **Theorems 1 to 7.** The pre-genesis results are of mixed kinds: 1 is true by definition, 2 holds under one convention, 3 is two observed replies, 4 is conceptual analysis, 5 and 6 have proofs, and 7 is a target with no proof. Statement 5 is "forced separation, non-unique lift", not a quotient-collision theorem.
3. **Model versions.** The pre-genesis [trial record](../../000_oepregen/02_trial_record.md) says the model identifier, settings and dates were not recorded. The "DeepSeek v0.0, v1.0, v1.1" labels in section 1 are not supported by that record.
4. **Examiner register size.** [`math/05`](../math/05_examiner_theorems_and_invariant_register.md) is titled "31 Core Theorems" but contains 29 `### Theorem` headings with 29 distinct identifiers (ENC-0111 to ENC-0140 without ENC-0121 and ENC-0125, plus ENC-0195). Updater B owns that file.
5. **Envelope.** The required-field list is in the current [packet_envelope_v2.schema.yaml](../../../../pfp/infrastructure/yaml/schemas/packet_envelope_v2.schema.yaml): 17 required fields, draft 2020-12, `$id: core.symbol-game.packet-envelope.v2`, no `contract_digest` or `task_digest`. The opened `required` list at pin `c419cc6beb` and at HEAD has 17 names, not 18.

## Read

Open [packet_envelope_v2.schema.yaml](../../../../pfp/infrastructure/yaml/schemas/packet_envelope_v2.schema.yaml). The `required` key lists 17 names. The first is `schema_version`. The last is `authority_effect`. Draft `2020-12` and the id `core.symbol-game.packet-envelope.v2` are the first two lines. `contract_digest` and `task_digest` are not in that list. The schemas folder beside it has 13 files whose names end in `schema.yaml`.

**Check.** A summary that says the envelope has 18 required fields fails. The opened list has 17.

## Hear

Say `$id` as "dollar id". Say `core.symbol-game.packet-envelope.v2` as "omega dot symbol hyphen game dot packet hyphen envelope dot v two". Say `schema_version` as "schema version" and `authority_effect` as "authority effect". Seventeen names is not eighteen names.

The recording for scene 2 is [scene2_narration_stage_index.wav](../curriculum/media/voiceovers/scene2_narration_stage_index.wav). This Read, Hear, and Watch block was not separately recorded.

## Watch

Four beats. Each on-screen line is at most 42 characters. Scene 2 already has its own recording, named above. This block was not separately recorded.

| Beat | On screen | Spoken |
| --- | --- | --- |
| 1 | required list has 17 names | Open the required list. It has seventeen names. |
| 2 | schema_version is first | Schema version is the first name. |
| 3 | authority_effect is last | Authority effect is the last name. |
| 4 | 17 is not 18 | Seventeen is not eighteen. A count of eighteen fails. |

---

The sections below are the historical monograph text of 2026-10-04, with broken links repointed or marked on 2026-10-20.

## Executive Summary & Epistemic Boundaries

This monograph establishes a unified, progressive mathematical, empirical, and architectural consolidation of the Proposal Fidelity Protocol (PFP) across four canonical, numbered repository estates:

1. **`000_pre_genesis/`** (now [`000_oepregen/`](../../000_oepregen/README.md)): Empirical trial logs, minimal inscription grammar, baseline theorems (Theorems 1 through 7), and the seven primary immune antibodies (AB-01 through AB-07).
2. **`02_mathematics/`** (now [`math/`](../math/README.md)): The finite mathematical spine, discrete cochain complexes ($d_1 d_0 = 0$), quotient obstruction calculus ($Q^1 = \operatorname{coker}(d_0)$), LP dual witness certifiers, the 31 extracted Examiner theorems (ENC-0111 through ENC-0195), and higher-dimensional HoTT path typing.
3. **`03_packetization/`** (historical, not present): Symbol Game Packetization Protocol prose. Host-packet contracts are now the YAML files in [`yaml/schemas/`](../../../../pfp/infrastructure/yaml/schemas/README.md). Fixtures are now in [`yaml/fixtures/`](../../../../pfp/infrastructure/yaml/fixtures/README.md) and [`yaml/cycle_balance/`](../../../../pfp/infrastructure/yaml/cycle_balance/README.md).
4. **`04_pfp_cec/`** (historical; same-named chapters 02, 03, 04, 12 and 13 are in this `docs/` directory): Filtration of proposals (`ADMIT`, `REFUSE`, `HOLD`, `USEFUL-BUT-UNSAFE`), four-axis separation, and the PR review loop. This directory does not define a prompt or a host packet.

```mermaid
graph TD
    subgraph "Stage 1: Empirical Genesis"
        E["000_pre_genesis/<br/>(Grammar, trials, baseline theorems, antibodies)"]
    end

    subgraph "Stage 2: Mathematical Spine"
        M["02_mathematics/<br/>(Primitive difference, OESOS laws, cochains, 31 Examiner theorems)"]
    end

    subgraph "Stage 3: Wire Protocol"
        P["03_packetization/<br/>(Kernel, envelope v2, family specs, 8 JSON schemas)"]
    end

    subgraph "Stage 4: Filtration & Governance"
        G["04_pfp_cec/<br/>(Surviving ideas, 4-axis separation, PR verification loops)"]
    end

    E --> M
    M --> P
    P --> G
```

### Constitutional Directives & Ceilings
* **`AuthorityEffect: None`**: Neither this monograph, nor any verifier receipt, nor any successful test replay, nor any LLM proposal mints external authority over uncontracted reality.
* **Zero Genesis Bias & Observer Quarantine**: Spacetime or state descriptions do not assume total, unindexed global observers. All operational measurements are formulated as observer-indexed state-effect pairings $\langle E, \rho \rangle_O$.
* **No-Container Discipline**: Mathematical spaces are not pre-existing unindexed containers. Difference precedes coordinate systems; relations precede metrics.

---

## 1. Stage 1: Empirical Genesis & Baseline Theorems

The empirical pre-genesis testing ([`000_oepregen/`](../../000_oepregen/README.md)) established the behavioral boundaries of primitive symbolic systems under LLM exploration (DeepSeek v0.0, v1.0, v1.1).

### Key Empirical Discoveries
1. **Quiescence (Theorem 1):** An unextended primitive regime $\langle\rangle$ has an empty transition relation (${\longrightarrow}_0 = \varnothing$). Movement requires an external demand or admitted obstruction rule.
2. **Display vs Discriminative Power (Theorem 2):** Expanding external prompt syntax ($P_n \subsetneq P_{n+1}$) does not endow the underlying system with internal observation operators ($O_n$).
3. **Successor Non-Uniqueness (Theorem 3):** Bare primitive difference does not uniquely determine a single canonical successor; constructing an expressivity tower requires an explicit minimality ordering.
4. **Quotient Collision (Theorem 5):** Distinct external strings ($\langle a\rangle, \langle ab\rangle$) collapse internally under coarse quotient projections ($q_1$).

### The Seven Primary Immune Antibodies
* **AB-01 (`SemanticOvercompletion`):** Blocks projecting uncontracted ontologies (SQL, HTML, set theory) into raw marks.
* **AB-02 (`PrematureRelation`):** Blocks declaring equivalence or distinction when the internal regime lacks a deciding observation rule.
* **AB-03 (`SyntaxSemanticsConflation`):** Blocks treating external reader metrics (string length) as internal regime properties.
* **AB-04 (`InjectedFalseProvenance`):** Blocks caller prompts that falsely attribute previous assertions to the transcript.
* **AB-05 (`StaleStateCertification`):** Blocks certifying state based on single-turn diffs instead of full transcript replay.
* **AB-06 (`StateErasureOnTaskDemand`):** Blocks silently overwriting the active state with hypothetical task symbols.
* **AB-07 (`LocalValidGlobalInvalid`):** Blocks steps that appear locally sound while violating global cochain boundary conditions.

---

## 2. Stage 2: The Finite Mathematical Spine

The mathematical spine ([`math/`](../math/)) establishes the exact calculus of difference, obstruction, and repair.

### 2.1 Genesis & The Two OESOS Rules
* **Primitive Difference ($\diamond$):** Nullary marked occurrence $\vdash \diamond : \mathsf{PrimitiveDifference}$ (`<>`).
* **SG-L0 (Graph Non-Determination):** Primitive Difference does not determine graph structure.
* **OESOS Governing Law:**
  * **Rule 1 (Same-Context Repair):** Attempt to discharge obstruction $\Omega$ using licensed transformations $\mathcal{R}_C$ inside the current context.
  * **Rule 2 (Context Extension):** If and only if structural exhaustion is proven ($\operatorname{Exhausted}_C(x)$ by certificate $E$), evaluate the least conservative context extension.
* **SG-L1 (R1 Priority):** An extension outcome $\mathsf{Extend}$ is strictly forbidden if a resolving path exists in $\operatorname{Reach}_C(x)$.

### 2.2 Quotient Obstruction & Exact Homology
Over discrete cochain complexes $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$:
* **Nilpotence:** $d_1 \circ d_0 = 0$.
* **Quotient Space:** $Q^1 = \operatorname{coker}(d_0) = C^1 / \operatorname{im}(d_0)$.
* **Cohomology Survivor Sector:** $H^1 = \ker(d_1) / \operatorname{im}(d_0)$.
* **Exact Convergence Norms:**
  $$\Phi_1(\omega) = \min_\alpha \|\omega - d_0 \alpha\|_1, \quad \Gamma_2(\omega) = \|d_1 \omega\|_1$$
* **LP Duality Soundness (ENC-0114):** Dual witness vector $y^*$ with zero duality gap ($\omega^T y^* = \|x^*\|_1$) certifies global optimality of primal repair $x^*$.

### 2.3 The Examiner Invariant Register (31 Extracted Theorems)
All 31 extracted theorems (ENC-0111 through ENC-0195) are documented under the Examiner Theoretical Minimum in [`05_examiner_theorems_and_invariant_register.md`](../math/05_examiner_theorems_and_invariant_register.md).

---

## 3. Stage 3: Wire Protocols & Schema Validation

The packetization chapters lived in `03_packetization/` (historical, not present). Prompt, prompt packet, host packet, schema, fixture, and receipt were defined in `packet_and_prompt.md` (historical, not present).

### 3.1 Envelope on disk
The host envelope is [`packet_envelope_v2.schema.yaml`](../../../../pfp/infrastructure/yaml/schemas/packet_envelope_v2.schema.yaml), draft 2020-12, `$id: core.symbol-game.packet-envelope.v2`. Its 17 required fields are listed in the schema itself. The older four-name shorthand `(packet_id, contract_digest, task_digest, payload)` is prose. `contract_digest` and `task_digest` are absent from the schema.

### 3.2 Schemas and fixtures in this tree
Contracts are the YAML files in [`yaml/schemas/`](../../../../pfp/infrastructure/yaml/schemas/README.md). Fixtures are the YAML files in [`yaml/fixtures/`](../../../../pfp/infrastructure/yaml/fixtures/README.md) and the cycle-balance files in [`yaml/cycle_balance/`](../../../../pfp/infrastructure/yaml/cycle_balance/README.md). The register of schemas is [`schema_register.yaml`](../../../../pfp/infrastructure/yaml/schemas/schema_register.yaml). The former catalogue chapter `03_packetization/05_schema_catalog_and_validation_gates.md` is not present.

### 3.3 The Run F handoff fixture
[`fix_run_f_long_horizon_task_packet.yaml`](../../../../pfp/infrastructure/yaml/fixtures/fix_run_f_long_horizon_task_packet.yaml) is the current bootstrap fixture (renamed from `run_f_long_horizon_task_packet_v2.yaml`). Its payload text includes `BOOTSTRAP_REFUSED`. The JSON filename used in older prose is absent.

---

## 4. Stage 4: Proposal Filtration & Verification Governance

The filtration estate ([`03_context_extension_calculus_and_foundations.md`](03_context_extension_calculus_and_foundations.md) and [`04_symbol_game_architecture.md`](04_symbol_game_architecture.md)) prevents speculative corruption of the codebase.

### 4.1 The Four-Axis Separation
* **Axis 1 (Surface Codec):** e.g. SymSys-36.
* **Axis 2 (Lift Depth):** Certified context extensions $d(C)$.
* **Axis 3 (Topological Rank):** 0-cell, 1-cell, 2-cell dimension within an admitted stage.
* **Axis 4 (Evidence / Authority Ceiling):** F0..F6, `AuthorityEffect: None`.

### 4.2 Surviving Ideas Ledger
Ledger evaluating research proposals across five zones (A to E) with four dispositions (`ADMIT`, `REFUSE`, `HOLD`, `USEFUL-BUT-UNSAFE`), ensuring speculative ideas cannot bypass verification gates.

---

## 5. Master Estate Map & Navigational Index (historical, 2026-10-04)

The tree below describes the former `ow/pfp_v0.2/` estate. None of its top-level directories exists under this strand at the 2026-10-20 pin; use the orientation table at the top.

```text
├── prompt_packets/                          <-- PromptPacketV0_1 typed prompt envelopes
├── host_packets/                            <-- content-addressed machine record envelopes
├── spans/                                   <-- role span byte range partitions (task, constraint, etc)
├── dialects/                                <-- wire formats and legends (dialects/wire for mss-boundary-v1)
├── codebooks/                               <-- external natural language symbol dictionaries
├── receipts/                                <-- immutable execution observation records
├── filtrations/                             <-- 04_pfp_cec 4-axis proposal decision records
├── 00_master_synthesis_and_cartography.md
├── schemas/                                   <-- YAML contracts (no *.schema.json child)
├── fixtures/                                  <-- run_f YAML fixtures; sidecar names a missing markdown file
├── packets/                                   <-- cycle-balance fixtures, unverified receipt skeleton
├── prompt_templates/                          <-- PromptPacketV0_1 templates
├── rewriting/                                 <-- mss-boundary-v1 prompt rewriting specs
├── pilot_output/                              <-- 64-call empirical corpus (results.md & tests.md)
│
├── 03_packetization/                          <-- chapters; grammar YAML copies; no schemas/ or fixtures/ child
│   ├── README.md
│   ├── 01_packet_kernel_and_sgpp_architecture.md
│   ├── 02_packet_family_specifications.md
│   ├── 03_proposal_generator_and_boundary_compiler.md
│   ├── 04_long_horizon_handoff_and_run_f_protocol.md
│   └── 05_schema_catalog_and_validation_gates.md
│
└── 04_pfp_cec/                                <-- proposal filter, documents 01–09
    ├── README.md
    ├── 01_filtration_principles_and_four_axis_separation.md
    ├── 02_surviving_ideas_ledger.md
    ├── 03_context_extension_calculus_and_foundations.md
    ├── 04_symbol_game_architecture.md
    ├── 12_pr_review_and_verification_loop.md
    ├── 06_swarm_architectural_charter_and_design_plan.md
    ├── 07_sentinel_ai_integration_and_product_boundary.md
    ├── 13_review_findings_and_pilot_runbook.md
    └── 09_symbol_game_architecture_and_core_boundary.md
```

<!-- source: 01_digest_and_canonical_serialization.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Data Type Specification: Canonical Serialization and Domain Digest"
kind: reference
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp/domain/packet_codec.py
  - pfp/domain/shared_kernel/canonical.py
  - engine/crates_rs/core_symbol_game_runtime/src/canonical.rs
last_verified: 2026-10-22
verification_scope: PacketCodec.seal and canonical marker read in source; the integer-2 framing hashes recomputed with hashlib; jcs.rs header read as an RFC 8785 module; no cross-language execution. Pin 305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d. jcs.rs was dirty in the worktree; the RFC 8785 header comment was present in the file as read.
---

# 01. Data Type Specification: Domain Digest & Canonical Serialization

**Status:** Canonical Data Type Reference  
**AuthorityEffect:** `None` (Defines byte-level encoding, length-delimited framing, and cryptographic digest calculation)  
**Governing Standard:** Examiner Theoretical Minimum & Claim Hygiene Rule  

---

## 1. Overview & Role in PFP

In the **Proposal Fidelity Protocol (PFP)**, digests bind proposals and receipts to specific encoded content. First identify the producer: different producers use different framing. A hexadecimal digest alone does not identify its encoding profile.

A SHA-256 **Digest** is a deterministic 64-character lowercase hexadecimal string. It may hash bare canonical bytes or a domain-framed stream, according to the named producer:

$$\operatorname{Digest} \in \mathtt{[a\text{-}f0\text{-}9]}^{64}$$

> **Claim discipline:** A matching digest supports integrity relative to the expected digest and the specified encoding. It does not establish the truth of a mathematical claim. NFC-normalized packet hashes identify normalized content; they do not preserve distinctions between every pair of original source byte strings.

| Producer | Bytes hashed | Meaning |
| --- | --- | --- |
| [PacketCodec](../../../../pfp/domain/packet_codec.py) | Bare SHA-256 of NFC-normalized, tagged canonical bytes | `payload_sha256` binds the payload; `envelope_sha256` binds the envelope with that digest field omitted. |
| [Domain canonical kernel](../../../../pfp/domain/shared_kernel/canonical.py) | Length-delimited domain tag followed by tagged canonical bytes | `domain_digest(domain, value)` binds a value within a named domain. This helper does not itself apply PacketCodec's NFC preprocessing. |
| [Rust canonical kernel](../../../../engine/crates_rs/core_symbol_game_runtime/src/canonical.rs) | Domain framing around `CanonicalValue` bytes | Inspect the actual producer and representation before asserting Python/Rust parity. |
| [Pydantic `PacketEnvelope`](../../../../pfp/domain/prompts/packets.py) (added 2026-10-20) | Bare SHA-256 of `json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=False)` over eight fields | `envelope_hash` binds `schema_id`, `version`, `task_data`, `protected_boundary`, `budget`, `candidate_payload`, `witness_data` and `authority_effect`. This is neither the tagged kernel nor RFC 8785: it is the plain `json.dumps` form that section 2.1 warns against, and it does not refuse floats. |

**Source check (2026-10-20, pin `c419cc6beb`).** `PacketCodec.seal` ([packet_codec.py](../../../../pfp/domain/packet_codec.py), lines 64-92) emits six fields: `schema_version: "2.0.0"`, `packet_family`, `payload_schema`, `payload_sha256`, `payload` and `authority_effect: "None"`, plus optional `parent_id` and `carrier_id`, then adds `envelope_sha256`. The YAML contract [packet_envelope_v2.schema.yaml](../../../../pfp/infrastructure/yaml/schemas/packet_envelope_v2.schema.yaml) requires 18 fields, sets `schema_version` to the constant `core.symbol-game.packet-envelope.v2` and forbids additional properties. A sealed PacketCodec envelope is therefore not an instance of that schema, even though both are called "envelope v2". `PacketCodec.verify` (lines 96-138) also treats a missing `authority_effect` as `"None"`. Treat the two as separate formats until an owner reconciles them. The Pydantic `PacketEnvelope` in the table above is a third record with yet another field set and hash profile.

Earlier versions of this page called all three paths RFC 8785 and described every hash as domain-framed. Those descriptions do not apply to PacketCodec. Historical receipts must be replayed with their original producer and profile.

---

## 2. Canonical Serialization Profiles

A payload needs a specified representation before hashing. The profiles below serve different purposes; they are not interchangeable encodings.

### 2.1 Tagged canonical JSON (`core-canonical-v1`)

The [shared kernel](../../../../pfp/domain/shared_kernel/canonical.py) encodes a closed type algebra as `[marker, tag, body]` arrays. For example, integer `2` becomes `["core-canonical-v1","int","2"]`; string `"2"` has a different tag. This retains distinctions that an ordinary JSON display may hide.

1. **Deterministic Mapping Order:** Exact string mapping keys are sorted by the kernel and encoded as tagged entries, rather than emitted as an ordinary JSON object.
2. **Zero Floats:** Binary floats are refused. Integers use decimal strings inside integer tags; `Fraction` values retain normalized numerator/denominator data inside fraction tags. A decimal-looking string remains a string.
3. **Minimal Whitespace:** No whitespace outside string literals (no spaces after colons or commas: `separators=(',', ':')`).
4. **Encoding:** Pure UTF-8 without Byte Order Mark (`\xef\xbb\xbf`).

PacketCodec first normalizes strings and mapping keys to NFC, rejecting keys that collapse to the same normalized key. It then computes bare SHA-256 over these tagged bytes. Its envelope hash includes the payload hash and envelope metadata and excludes `envelope_sha256` itself.

This is **not RFC 8785/JCS**. Separate JCS helpers and the [Rust JCS module](../../../../engine/crates_rs/core_symbol_game_runtime/src/jcs.rs) have their own contracts. Their names do not change PacketCodec's implementation. Do not substitute `json.dumps(payload, sort_keys=True)` for the tagged kernel.

**Check:** Do integer `2`, string `"2"`, and a rational `2/1` necessarily have the same digest? No: their type tags differ. Conversely, canonically equivalent Unicode spellings can share a PacketCodec hash after NFC.

### 2.2 Profile B: Minimal Carrier Wire ($\Gamma_{38}$)
Used for AST trees, primitive differences, and rewrite operators.

- **Alphabet:** $\Gamma_{38} = \{\mathtt{a\text{-}z}\} \cup \{\mathtt{0\text{-}9}\} \cup \{\mathtt{<}, \mathtt{>}\}$.
- **Scope:** The following is a teaching grammar sketch, not the PacketCodec envelope schema. Angle brackets are delimiters; the alphabet has no whitespace. Use the selected [grammar entrypoint](../grammar/README.md) for its actual admission rules.
  ```ebnf
  Packet      ::= Diff | Atom | Application
  Diff        ::= "<>"
  Atom        ::= "<" [a-z0-9]+ ">"
  Application ::= "op<" Packet+ ">"
  ```

---

## 3. Length-Delimited Domain Framing Algorithm

The `domain_digest` helper separates message types with a non-empty **Domain Tag** and explicit big-endian length framing. PacketCodec's payload and envelope hashes do not call this helper:

$$\operatorname{Framed}(D, P) = \operatorname{len}(D)_{4\text{ bytes, big-endian}} \parallel D \parallel \operatorname{len}(P)_{8\text{ bytes, big-endian}} \parallel P$$

$$\operatorname{domain\_digest}(D, P) = \operatorname{SHA256}(\operatorname{Framed}(D, P)).\operatorname{hexdigest}()$$

### 3.1 Field Layout

| Offset | Length | Field | Encoding | Description |
|---|---|---|---|---|
| `0` | 4 bytes | `domain_length` | Big-endian uint32 | Byte length of the domain separator string $D$ |
| `4` | $L_D$ bytes | `domain_bytes` | UTF-8 | Domain identifier (e.g. `core.symbol-game.packet-envelope.v2`) |
| $4 + L_D$ | 8 bytes | `payload_length` | Big-endian uint64 | Byte length of the canonically serialized payload $P$ |
| $12 + L_D$ | $L_P$ bytes | `payload_bytes` | Canonical bytes | Byte stream produced by canonical serialization |

### 3.2 Worked example: framing the integer `2`

Take domain $D$ = `core.symbol-game.packet-envelope.v2` and value `2`.

1. Canonical payload: `canonical_bytes(2)` is the UTF-8 encoding of `["core-canonical-v1","int","2"]` (`_wire` in [canonical.py](../../../../pfp/domain/shared_kernel/canonical.py) returns `[CANONICAL_MARKER, "int", str(value)]`; `canonical_json` uses `separators=(",", ":")`). That string has $L_P = 32$ bytes.
2. Domain bytes: the tag has $L_D = 36$ ASCII bytes.
3. Length prefixes: `len(D)` as 4 big-endian bytes is `00000024` (hex 24 = 36); `len(P)` as 8 big-endian bytes is `0000000000000020` (hex 20 = 32).
4. Total framed length: $4 + 36 + 8 + 32 = 80$ bytes. The payload starts at offset $12 + L_D = 48$.
5. Digests: SHA-256 of the 80 framed bytes is `0497e3c9b8bd228d8043f5c3645c1bffdf1cc01775f554ced565b80f74aa182b`. Bare SHA-256 of the 32 payload bytes alone is `fc605a0ab9dbf93dfbd3cf572d9fc1a85f89302a5ab8ecf92e060aff45b60408`.

These two hex values were computed on 2026-10-20 with a standalone `hashlib` re-implementation of the algorithm above, not by calling the repository function. The same steps were repeated on 2026-10-22. Both hex strings were unchanged. They show that the same value gives different digests under the framed and bare profiles. Before relying on them in a receipt, recompute with `pfp.domain.shared_kernel.canonical.domain_digest`.

### 3.3 Hear and watch the integer 2

The sealer a learner should name first is PacketCodec. It normalizes strings to Unicode normalization form C, which is said "N F C". It then writes the marker `core-canonical-v1`, said "omega canonical version one". It then takes SHA-256, said "SHA two hundred fifty six", of those bytes. The module `jcs.rs` is a different program. It implements RFC 8785. Its name does not change PacketCodec.

Take the integer 2 before the general rule. Its tagged payload is the 32-byte text `["core-canonical-v1","int","2"]`. Bare SHA-256 of those bytes begins `fc605a0a`. Framing that payload with the 36-byte domain `core.symbol-game.packet-envelope.v2` produces 80 bytes. SHA-256 of those 80 bytes begins `0497e3c9`. The full hex strings are in section 3.2.

**Check.** Do the 32-byte hash and the 80-byte hash name the same digest? No. A procedure that prints one hex string for both profiles fails this check.

#### Spoken segment

About 40 seconds. One idea: two lengths, two digests. No screen is required.

"The integer two is sealed as omega canonical version one, tag int, body two. That text is thirty-two bytes. Its bare SHA two hundred fifty six digest is not the digest of the eighty framed bytes. The framed form puts a thirty-six byte domain in front. If someone reports one digest for both forms, the check fails."

#### Video beats

Worked example: integer 2, bare versus framed. Narration matches the spoken segment.

| Time | On screen | Narration |
| --- | --- | --- |
| 00:00 | integer 2 | The integer two is sealed as omega canonical version one, tag int, body two. |
| 00:10 | 32 bytes | That text is thirty-two bytes. |
| 00:18 | bare digest fc605a0a | Its bare SHA two hundred fifty six digest is not the digest of the eighty framed bytes. |
| 00:28 | 80 bytes, domain 36 | The framed form puts a thirty-six byte domain in front. |
| 00:36 | two digests | If someone reports one digest for both forms, the check fails. |

---

## 4. Domain-tag reference register

The following retained names describe domain-framed artifacts. They do not supply a tag to PacketCodec, and this source inspection does not freshly validate every listed producer or historical version.

| Domain Tag | Target Payload | Active Path |
|---|---|---|
| `core.symbol-game.packet-envelope.v2` | Candidate proposal packet identity | `core_symbol_game::protocol` (`PACKET_ID_DOMAIN`, [protocol.rs](../../../../engine/crates_rs/core_symbol_game/src/protocol.rs) line 27) |
| `core.symbol-game.execution-receipt.v3` | Local CI verification receipt | Historical. No `core_symbol_game::receipt` module and no producer of this tag were found at the 2026-10-20 pin. |
| `core.symbol-game.state.v1` | Machine state representation | Historical. No producer of this tag was found in Python or Rust source at the 2026-10-20 pin. |
| `core.symbol-game.retained-profile-problem.v1` | CEC retained-difference problem | [`retained_profile_cec_bridge.py`](../../../../pfp/infrastructure/adapters/retained_profile_cec_bridge.py) line 296 |
| `core.symbol-game.active-obstruction.v1` | Active obstruction record | same file, line 384 |
| `core.symbol-game.cec-child-packet.v1` | CEC conservative extension proposal | same file, line 859 |
| `core.oesos.rust-prime-host-request.v1`, `...-outcome.v1`, `...-registry.v1` | Rust Prime host request, outcome and registry | `core_symbol_game::protocol` (`REQUEST_DOMAIN`, `OUTCOME_DOMAIN`, `HOST_REGISTRY_DOMAIN`, lines 24-26) |

---

## 5. Reference Implementation

### Python: actual domain-framing helper

```python
import hashlib
from typing import Any
from pfp.domain.shared_kernel.canonical import canonical_bytes, CanonicalizationError

def domain_digest(domain: str, value: Any) -> str:
    """SHA-256 digest with an explicit, length-delimited domain separator."""
    if not domain:
        raise CanonicalizationError("digest domain must be non-empty")
    domain_bytes = domain.encode("utf-8")
    payload = canonical_bytes(value)
    framed = (
        len(domain_bytes).to_bytes(4, "big")
        + domain_bytes
        + len(payload).to_bytes(8, "big")
        + payload
    )
    return hashlib.sha256(framed).hexdigest()
```

### Rust: illustrative framing equivalent

This snippet illustrates the framing only. The current source exposes `framed_sha256(domain, payload)` and a `domain_digest(domain, &CanonicalValue)` wrapper ([canonical.rs](../../../../engine/crates_rs/core_symbol_game_runtime/src/canonical.rs) lines 541-567). `framed_sha256` converts lengths with `u32::try_from(..).expect(..)` and `u64::try_from(..).expect(..)`, so an oversized domain panics instead of returning an error. It is not a verbatim current API signature.

```rust
use sha2::{Digest as ShaDigest, Sha256};

pub fn domain_digest(domain: &str, payload: &[u8]) -> Result<String, CanonicalError> {
    if domain.is_empty() {
        return Err(CanonicalError::EmptyDomain);
    }
    let mut hasher = Sha256::new();
    hasher.update(&(domain.len() as u32).to_be_bytes());
    hasher.update(domain.as_bytes());
    hasher.update(&(payload.len() as u64).to_be_bytes());
    hasher.update(payload);
    Ok(format!("{:x}", hasher.finalize()))
}
```

<!-- source: 02_surviving_ideas_ledger.md -->

# 02. Surviving Ideas Ledger: PFP & CEC

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/docs/` (historically `ow/pfp_v0.2/04_pfp_cec/`, which no longer exists)  
**Parent Document:** [`README.md`](README.md)  
**Status:** Canonical Filtration Ledger  

> **Source check (2026-10-20, pin `c419cc6beb`).** This ledger records dispositions of ideas. A disposition is not a machine gate: no code reads these entries, and an `ADMIT` row does not mean the idea is implemented. Current status of the implementation claims below:
>
> | Entry | Claim in the ledger | What source shows at the pin |
> | --- | --- | --- |
> | A-1 | SymSys-36 surface codec | No code names SymSys-36. The current minimal wire alphabet in [01](01_digest_and_canonical_serialization.md) has 38 glyphs (`a-z`, `0-9`, `<`, `>`). The round-trip parser test is still a next test. |
> | B-1 | "Directly implemented in sovereign Rust solvers" | A finite cochain carrier exists: `PromptCellComplex` and `to_exact_complex` in [cochain.rs](../../../../engine/crates_rs/core_symbol_game_runtime/src/cochain.rs) (lines 44-176), over exact `BigRational`. No contraction benchmark was found. |
> | B-2 | 10,000-complex property test | Not found; still a next test. |
> | B-3 | Admitted as `GTFOC-CHECK-01` | The identifier appears only in this ledger and in a skill reference index (`panep-math-and-physics-prof/references/spine_index.md`); no checker carries it. |
> | C-1 | Four-field kernel `packet_id`, `contract_digest`, `task_digest`, `payload` | The current [packet_envelope_v2.schema.yaml](../../../../pfp/infrastructure/yaml/schemas/packet_envelope_v2.schema.yaml) requires 18 fields and has no `contract_digest` or `task_digest`. Read C-1 as a historical design, not the current schema. |
> | D-2 | 2-colored operad toy fixture in Lean 4 | Not checked in this pass. |

---

## 1. Purpose & Revision-Open Posture

This ledger tracks research ideas, architectural proposals, and mathematical analogies evaluated under the **Fail-Closed Filtration Gate**. Ideas that clear admission criteria survive here with explicit hedges, corpus links, and next test obligations. Ideas that fail are refused with typed reasons.

### Standing Principle: Nothing Is Fixed For Life
The Symbol Game and Context Extension Calculus (CEC) were invented before the full mathematical spine was completed. They remain **revision-open**:
* **Grammar & Packets:** Can be redesigned if a cleaner discrete carrier yields smaller residuals.
* **MSS-$k$ Hierarchy:** Can be rebuilt from the reconstruction spine and genesis foundations.
* **Pipeline Gates:** Can be reshaped if a cleaner monadic or cochain structure fits.
* **External Analogies (operads, sheaves, physics):** Treated strictly as **heuristics and research programs**, never as automatic claim promotions.

---

## 2. Surviving Ideas Catalog

Below is the structured ledger of research ideas across five core technical zones.

---

### Zone A: Surface Codecs & Minimal Symbol Systems (SymSys / MSS)

#### Entry A-1: `SymSys-36 Surface Codec`
* **Classification:** `USEFUL BUT UNSAFE SOURCE NOTE`
* **Core Idea:** A 36-token surface alphabet combining delimiters, operators, and state indices.
* **Evaluation:** Useful as an experimental wire representation, but prose conflated surface token count with context depth.
* **Disposition:** Admitted as a concrete candidate codec under Axis 1 only. Strictly barred from claiming higher context depth ($d(C)$).
* **Next Test:** Bounded parser test asserting round-trip fidelity over valid expressions.

#### Entry A-2: `GDP-0 Genesis Difference Presentation`
* **Classification:** `ADMIT (Research Programme)`
* **Core Idea:** The minimal presentation regime that can register and preserve one witnessed, non-self-resolving difference without importing uncontracted object-language syntax.
* **Evaluation:** Clears all 5 criteria. Essential ground-state definition ($L_0$).
* **Disposition:** Admitted as canonical foundation.
* **Next Test:** Lean 4 formalization of nullary difference non-entailment.

#### Entry A-3: `MSS-k Expressivity Tower`
* **Classification:** `ADMIT (Research Programme)`
* **Core Idea:** Staged hierarchy of symbolic systems where level $k+1$ is reached only after level $k$ is certified exhausted.
* **Evaluation:** Formulates OESOS Rule 2 in discrete symbol systems.
* **Disposition:** Admitted. Requires explicit conservative extension proofs between stages.
* **Next Test:** Constructing finite exhaustion certificates for $k=0 \to k=1$.

---

### Zone B: Quotient Obstruction Calculus & Cohomology

#### Entry B-1: `Discrete Cochain Complex (C^0 -> C^1 -> C^2)`
* **Classification:** `ADMIT (Research Programme)`
* **Core Idea:** Mapping symbolic discrepancies to 1-cochains, repairs to 0-coboundaries, and integrability defects to 2-cochains.
* **Evaluation:** Clears all criteria. Directly implemented in sovereign Rust solvers.
* **Disposition:** Admitted as core mathematical foundation.
* **Next Test:** Exact rational matrix contraction benchmarks in `core_symbol_game_runtime`.

#### Entry B-2: `LP Duality for L1 Residual Minimization`
* **Classification:** `ADMIT (Research Programme)`
* **Core Idea:** Using linear programming duality to certify that a proposed repair attains the global minimum $L_1$ residual norm via zero duality gap.
* **Evaluation:** Mathematically sound, fully decidable over $\mathbb{Q}$.
* **Disposition:** Admitted. Governed by Theorem ENC-0114.
* **Next Test:** Property-based testing of dual feasibility witnesses across 10,000 random complexes.

#### Entry B-3: `Čech Contextual Obstruction Gate`
* **Classification:** `ADMIT (Research Programme)`
* **Core Idea:** Gluing local agent observations across overlapping contexts using Čech 1-cohomology.
* **Evaluation:** Provides rigorous multi-agent consensus without heuristic voting.
* **Disposition:** Admitted as `GTFOC-CHECK-01`.
* **Next Test:** Multi-agent patch reconciliation fixture in `operations`.

---

### Zone C: Packetization & Wire Protocols

#### Entry C-1: `Four-Field Packet Kernel`
* **Classification:** `ADMIT (Research Programme)`
* **Core Idea:** Binding every transmission to `packet_id`, `contract_digest`, `task_digest`, and `payload`.
* **Evaluation:** Eliminates uncontracted conversational drift; enforces strict hash-chain provenance.
* **Disposition:** Admitted as the SGPP v2 design of its time. Superseded: the current envelope schema does not carry `contract_digest` or `task_digest` (see the source check above).
* **Next Test:** JSON schema validation gate integration in CLI runners.

#### Entry C-2: `Unrestricted Natural Language Packet Wrapper`
* **Classification:** `REFUSE`
* **Core Idea:** Wrapping unconstrained free-form conversational chat in JSON envelopes and claiming it constitutes a formal calculus.
* **Refusal Reason:** **Semantic Laundering**. Putting JSON braces around unparsed natural language does not make it mathematically verifiable.
* **Next Test:** None. Blocked fail-closed.

---

### Zone D: Higher Mathematics & Type Theory

#### Entry D-1: `HoTT Identity Paths for Claim Equality`
* **Classification:** `ADMIT (Research Programme)`
* **Core Idea:** Treating claim equivalence between agent proposals as identity types (paths in a homotopy space), requiring a verified 2-cell deformation.
* **Evaluation:** Mathematically rigorous; prevents surface string matching from claiming semantic identity.
* **Disposition:** Admitted as advanced theoretical lens.
* **Next Test:** Prototype path-checker for candidate AST rewrites.

#### Entry D-2: `Higher Operad Algebra for Skill Composition`
* **Classification:** `HOLD`
* **Core Idea:** Modeling agent skill invocation as arrows in a colored operad.
* **Status:** Highly promising, but current implementations lack mechanized associativity proofs.
* **Disposition:** Held in research quarantine until toy proof kernel is provided.
* **Next Test:** 2-colored operad toy fixture in Lean 4.

---

### Zone E: Physical & Biological Analogies (Quarantined)

#### Entry E-1: `Higgs Mechanism Analogy for Mass Acquisition`
* **Classification:** `USEFUL BUT UNSAFE SOURCE NOTE`
* **Core Idea:** Analogizing obstruction mass $\Phi_1 > 0$ to gauge symmetry breaking and the Higgs mechanism.
* **Disposition:** Quarantined. May be used as an intuitive pedagogical metaphor in informal discussions, but strictly forbidden from entering formal theorem statements or paper claim ledgers.

#### Entry E-2: `Friston Markov Blankets for Agent Boundaries`
* **Classification:** `HOLD`
* **Core Idea:** Using active/sensory states to formalize agent epistemic boundaries.
* **Disposition:** Held pending mathematical definition of discrete variational free energy over finite cochain spaces.

<!-- source: 03_context_extension_calculus_and_foundations.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Context Extension Calculus (CEC) & PFP Foundations Monograph"
kind: monograph
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp/infrastructure/adapters/retained_profile_cec_bridge.py
  - pfp/use_cases/cec_bridge.py
  - education/documentation/004_oepfp
last_verified: 2026-10-20
verification_scope: source inspection of the CEC bridge modules and stage definitions; no test run
---

# 03. Context Extension Calculus (CEC) & PFP Foundations Monograph

**Status:** Canonical Foundations Monograph  
**AuthorityEffect:** `None`  
**Governing Standard:** Examiner Theoretical Minimum & Claim Hygiene Rule  

---

## 1. Introduction: The Two Pillars of Symbolic Evolution

The **Proposal Fidelity Protocol (PFP)** and **Context Extension Calculus (CEC)** provide the operational and evolutionary framework for autonomous symbolic reasoning:

```mermaid
graph LR
    subgraph "PFP: Within-Context Integrity"
        P1["Candidate Proposal"] --> P2["Fidelity Gate"]
        P2 --> P3["Same-Context Repair R1"]
        P3 --> P4["Execution Receipt"]
    end

    subgraph "CEC: Cross-Context Growth"
        C1["Certified Exhaustion E"] --> C2["Conservative Lift R2"]
        C2 --> C3["Enlarged Context C'"]
        C3 --> C4["Descent Map & Invariants"]
    end

    P4 -- "Exhaustion Witness" --> C1
```

* **Proposal Fidelity Protocol (PFP):** Governs execution **within a frozen context** $C$. It validates schema conformance, executes deterministic same-context repairs, evaluates exact rational residuals ($\Phi_1, \Gamma_2, \Xi$), and emits immutable receipts.
* **Context Extension Calculus (CEC):** Governs **growth between contexts** ($C \to C'$). It evaluates structural exhaustion certificates, audits candidate extensions for old-language conservativity, and checks skeleton preservation under the declared assumptions.

---

## 2. Genesis Difference Presentation (GDP-0)

Before symbolic systems can construct complex towers, they must anchor to the ground state.

### 2.1 The Minimal Presentation Problem
How can a computational system register the occurrence of a distinction without importing ungrounded assumptions (such as Cartesian coordinates, arithmetic, or graphs)?

**Definition (GDP-0 Regime):**  
GDP-0 is the minimal formal regime capable of registering and preserving exactly one witnessed difference:
$$\Sigma_{\text{GDP-0}} = \{ \langle, \rangle \}$$
* Contains a single state: $\langle\rangle$.
* Has an empty internal transition relation: ${\longrightarrow}_0 = \varnothing$.
* Possesses zero observation operators: $O_0 = \varnothing$.

### 2.2 Quiescence as Security Fence
By Theorem 1 (No-Transition Quiescence), GDP-0 cannot spontaneously mutate into a richer state. The [pre-genesis results chapter](../../000_oepregen/03_results_and_arguments.md) classifies this statement as "true by definition": an empty transition relation has no successors. Any movement requires:
1. An external demand or proposal;
2. An explicit obstruction measurement;
3. An admitted context extension.

---

## 3. Definition of Context Extension Calculus (CEC)

**CEC = Context Extension Calculus.**

It is the protocol that decides whether a Symbol Game context $C$, already certified structurally exhausted, may be replaced by a larger context $C'$. It represents Layer 5 of the PFP mathematics.

A candidate extension is a 6-tuple:
$$e = (C, C', \iota, \pi, \Delta_C, \mathcal{W})$$

| Component | Formal Meaning |
|---|---|
| $C$ | Exhausted parent context of depth $n$ |
| $C'$ | Candidate enlarged context of depth $n+1$ |
| $\iota : X_C \to X_{C'}$ | Injective embedding of parent states |
| $\pi : X_{C'} \rightharpoonup X_C$ | Partial forgetful projection (descent map) |
| $\Delta_C$ | Explicit delta of net-new admitted structure |
| $\mathcal{W}$ | Witness that $C'$ resolves the specific obstruction that exhausted $C$ |

### 3.1 Conservativity Requirement
The extension is admitted only if it is **conservative**:
$$C' \models \iota(\phi) \iff C \models \phi$$
for every sentence $\phi$ of the parent language, and distinct parent states remain distinct under $\iota$ ($\iota(x) = \iota(y) \implies x = y$).

### 3.1a Worked example: separating `<a>` from `<ab>`

This instance uses only the pre-genesis record ([results chapter, section 5](../../000_oepregen/03_results_and_arguments.md)). The predicate is a supplied operation; the trials did not derive it.

| Component | Value in this example |
| --- | --- |
| $C$ | Inscriptions `<a>`, `<ab>`, `<aa>` with observation set $O = \varnothing$. Every pair is observationally equivalent, so a task that needs different answers on `<a>` and `<ab>` has no correct answer from the common profile. That is the exhaustion witness. |
| $C'$ | The same inscriptions with $O' = \{g\}$, where $g(x)$ = "the payload contains `b`". |
| $\iota$ | Identity on inscriptions. It is injective. |
| $\pi$ | Forget $g$. On every embedded state $\pi(\iota(x)) = x$. |
| $\Delta_C$ | Exactly one new observation, $g$. |
| $\mathcal{W}$ | $g($`<a>`$) = $ false and $g($`<ab>`$) = $ true, so the pair is now separated. |

Conservativity check: sentences that mention only inscription identity keep their truth value under $\iota$. The parent equivalence relation does not: `<a>` $\approx_0$ `<ab>` holds in $C$, while the corresponding relation over $O'$ fails in $C'$. That change is the intended resolution. A CEC audit must therefore declare which parent predicates are protected by the conservativity condition of section 3.1; observational equivalence over the old observation set cannot be one of them.

Non-uniqueness check: $f(x)$ = "the payload has more than one position" also separates the pair ($f($`<a>`$)$ false, $f($`<ab>`$)$ true), but $f($`<aa>`$)$ is true while $g($`<aa>`$)$ is false. Two different admissible $C'$ therefore resolve the same obstruction. Selecting one needs an explicit minimality or preference rule.

### 3.2 The Three-Way Separation of Powers
In the three-way separation used across the repository estate, CEC governs strictly the middle term:

$$\boxed{\text{Repair within frozen context} \;\neq\; \text{Extend representation (CEC)} \;\neq\; \text{Promote or authorize}}$$

1. **Repair** is $\operatorname{EndRep}_{\mathcal{C}}$ (same-level operator rewriting).
2. **Extension** is $\Lambda_n \to \Lambda_{n+1}$ (subject to the 9 extension audit conditions).
3. **Promotion** is $\Omega$ (outside CEC; reserved for human cryptographic signing).

---

## 4. Canonical Execution Chains (CEC)

When a problem exhausts context $C_n$, CEC constructs an auditable, step-by-step ladder of conservative extensions:

$$C_0 \xrightarrow{\;e_1\;} C_1 \xrightarrow{\;e_2\;} C_2 \dots \xrightarrow{\;e_k\;} C_k$$

### 4.1 Five Invariants of Admissible Execution Chains
1. **Monotone Depth:** Context depth increases strictly by 1 at each extension step ($d(C_{i+1}) = d(C_i) + 1$).
2. **Conservative Embedding:** Each step provides an injective embedding $\iota_i : C_i \hookrightarrow C_{i+1}$ preserving all existing truths.
3. **Surviving Skeleton:** Core relational skeletons are invariant under projection: $\pi_i(\operatorname{skel}_{i+1}(\iota_i(x))) = \operatorname{skel}_i(x)$.
4. **Exhaustion Prerequisite:** Step $e_{i+1}$ is invalid unless step $i$ emits a verified exhaustion certificate $E_i$.
5. **No Autonomous Promotion:** Completing a chain produces an audit receipt with `AuthorityEffect: None`. External promotion requires human cryptographic signing.

---

## 5. Implementation Reality in Sovereign Code

The module `retained_profile_cec_bridge.py` (`pfp/infrastructure/adapters/retained_profile_cec_bridge.py`) is an isolated finite reference evaluator implementing the CEC pattern on a concrete carrier:
* A retained difference exists before an observer;
* An observer induces a profile difference and a zero relation;
* Only a protected retained difference hidden by that observer is an **active obstruction**;
* A declared finite controller returns one of three deterministic terminals:
  1. A same-level repair;
  2. A typed refusal;
  3. A replayable conservative-extension proposal (`CECChildPacketV1` with signature, retraction, and state maps).

The implementation requires replay of every preservation obligation and fails closed on malformed evidence. It does not replace the Symbol Game router and mints zero authority.

---

## 6. Protocol vs. Calculus Demarcation & Three-Tier Decomposition

A central clarification in the Symbol Game architecture is that PFP is an operational verification loop, not a calculus:

$$\boxed{
\begin{aligned}
\text{Operational Protocol:} & \quad \mathbf{PFP} \quad (\text{Numbered Verification Pipeline: Produce } \to \text{ Freeze } \to \text{ Evaluate } \to \text{ Receipt}) \\
\text{Intra-Context Calculus:} & \quad \mathbf{FOC} \quad (\text{Finite Obstruction Calculus: Same-level repair } \operatorname{EndRep}_{\mathcal{C}}, \Phi_1, \Gamma_2, \Xi, \text{ LP duality}) \\
\text{Inter-Context Calculus:} & \quad \mathbf{CEC} \quad (\text{Context Extension Calculus: Cross-context ascent } C_n \xrightarrow{e} C_{n+1}, \text{ conservative descent } \pi) \\
\text{Syntactic & Digest Calculus:} & \quad \mathbf{Wire / Digest} \quad (\text{Canonical JSON / } \Gamma_{38}, \text{ length-delimited framed } \operatorname{domain\_digest})
\end{aligned}
}$$

Stage count at the 2026-10-20 pin: the earlier text said "8-Stage". The public controller [controller.yaml](../../../../pfp/infrastructure/yaml/stages/controller.yaml) declares `public_stage_count: 11`, `StageName` in [stages.py](../../../../pfp/domain/stages/stages.py) lists the same eleven names (admit through evidence_plan), and `run-seed --stages` accepts 1 to 11 with default 5 ([pfp.py](../../../../pfp/entrypoints/cli/pfp.py) line 75). The separate finite-QM research workflow has six stages P0 to P5 ([22](../../../workflows/wf20_derivation_loop_with_lift_grants/pilots/finite_qm_prompt/stages_and_mode.md)).

### Verdict on Needing CEC:
1. **For fixed-context PFP runs:** CEC is **not** invoked. PFP verifies candidates against the declared context contracts; if an obstruction cannot be repaired at depth $n$, PFP fails closed and emits a typed refusal (`REFUSED`, `NO_ACTIVE_OBSTRUCTION`, or `OpenObstruction`).
2. **For symbolic expressivity evolution:** CEC is **strictly needed** as the only formal gate that licenses context enlargement without importing uncontracted semantic drift or fake theorems.
3. **Action:** Retain CEC solely with the single expansion **Context Extension Calculus**, eliminating the obsolete "Continuous Evaluation Criterion" stub and the false abbreviation "Cochain Equivalence Class".

---

## 7. Audit of Legacy Expansions & Findings

A comprehensive census of the repository estate identified three distinct historical expansions for the acronym CEC:
1. **Context Extension Calculus:** The load-bearing, mathematically grounded definition formalized in `math/04_conservative_context_extension_and_descent.md`, `levels/`, and `retained_profile_cec_bridge.py`.
2. **Continuous Evaluation Criterion (slated for retirement, still present):** At the 2026-10-20 pin the stub remains in [`domain/ports/cec_bridge.py`](../../../../pfp/domain/ports/cec_bridge.py) (`ICecBridgeAdapter`, docstring "Continuous Evaluation Criterion"), [`use_cases/cec_bridge.py`](../../../../pfp/use_cases/cec_bridge.py) and [`infrastructure/adapters/cec_bridge_adapter.py`](../../../../pfp/infrastructure/adapters/cec_bridge_adapter.py). Both implementations return `status: REFUSED` with `refusal_code: CEC_EVALUATOR_UNAVAILABLE`. Continuous metrics conflict with PFP's exact rational arithmetic.
3. **Cochain Equivalence Class (retired in this document, still registered):** At the 2026-10-20 pin, [`abbreviations.yaml`](../../../../governance/sentinel_councils/documentation/abbreviations.yaml) line 59 still gives `expansion: Cochain Equivalence Class`. No backing code was found. The register needs its own correction; this page cannot change it.

---

## 8. Claim Hygiene Compaction Envelope

1. **What this monograph supports:**
   - Supports the formal definition of Context Extension Calculus as a 6-tuple governing conservative context ascent.
   - Supports the finite reference implementation in `retained_profile_cec_bridge.py` as an executable model of observer-indexed obstruction and extension proposals.
   - Supports the three-tier decomposition separating the PFP operational protocol from intra-context FOC and inter-context CEC.

2. **What this monograph does not support:**
   - Does not support autonomous, unverified self-promotion of context depth.
   - Does not support continuous or floating-point metric evaluation under the name CEC.
   - Does not support claims that CEC eliminates all possible reasoning errors outside the declared context language.

3. **Narrowest defensible claim:**
   - CEC defines a formal 6-tuple and audit criteria for conservative context extensions in finite symbol games, implemented in reference Python code under fail-closed verification.

4. **Next test needed:**
   - Execute `py -3.12 -m pytest pfp/tests/test_cec_bridge_unavailable.py` to verify typed refusal behavior on unconfigured continuous metrics.

<!-- source: 04_symbol_game_architecture.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Symbol Game Architecture & Repair Specification"
kind: architecture
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp
  - engine/crates_rs/core_symbol_game
  - engine/crates_rs/core_symbol_game_runtime
last_verified: 2026-10-20
verification_scope: runtime names checked against the tracked file list; design sections not re-derived
---

# 04. Symbol Game Architecture & Repair Specification

> **Implementation status (October 4, 2026):** This is design/source material.
> The runnable local scope and unresolved targets were recorded in
> `review_findings.md` and a PFP50 inventory under
> `001_finite_obstruction_calculus/plans/`; neither file is present at the
> 2026-10-20 pin. The nearest current records are
> [13_review_findings_and_pilot_runbook.md](13_review_findings_and_pilot_runbook.md)
> and the PFP50 derivation control
> [plan_7d_pfp50_catalog](../../../../atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/derivation_controls/plan_7d_pfp50_catalog/derivation.md).
> Gate/mode YAML is not evidence of execution. These reference demos are not
> wired into a 13-gate Adversary/Adversary pipeline, and no live-provider completion
> or general theorem follows from their local checks.

> **Current-source status (2026-10-20, pin `c419cc6beb`).** Most runtime names in
> this page describe an earlier Rust crate layout. Checked against the tracked
> file list:
>
> | Named in this page | At the pin |
> | --- | --- |
> | Binaries `run_proof_pipeline`, `run_operator_tower`, `run_genesis`, `symproof`, `symsys-pipeline` and the `cargo run` commands below | Not present. The Rust binaries are `core_symbol_game` ([Cargo.toml](../../../../engine/crates_rs/core_symbol_game/Cargo.toml)), `symgam` ([runtime Cargo.toml](../../../../engine/crates_rs/core_symbol_game_runtime/Cargo.toml)) and four `verify_phi*` / `verify_wall_functionals` binaries under `core_symbol_game/src/bin/`. |
> | Modules `proof_pipeline.rs`, `pipeline_run.rs`, `sn_encoder.rs`, `prompt_builder.rs`, `prompt_router.rs`, `parse_response.rs`, `http_backend.rs`, `file_backend.rs`, `claude_backend.rs`, `mode.rs` | Not present in any tracked crate. |
> | Mode directories `yaml/mode_1_candidate_ideas_proposer`, `yaml/mode_2_proofer`, `yaml/mode_5_operator` with `stage_1_compression_gate.yaml` ... `stage_8_evidence_plan.yaml` | Kept as teaching contracts under [`_how_to_play/contracts/`](../_how_to_play/contracts/symbol_game.contract.yaml). No current runtime loads them. |
> | "Stage 1 is the Compression Gate and Stage 8 is the Evidence Plan" | Historical. The public runtime ([controller.yaml](../../../../pfp/infrastructure/yaml/stages/controller.yaml)) has 11 stages: 1 admit, 2 ideation, 3 audit, 4 l2_extraction, 5 evaluation (host), 6 adversarial, 7 challenge_replay, 8 selection, 9 receipt, 10 hand_off, 11 evidence_plan. |
> | `AuthorityCeiling` five-level chain (PO-CEIL-001) and `mode.rs` | `proof_obligations.md` and `mode.rs` are not present. The current Rust `AuthorityCeiling` in [xi_diagnostic.rs](../../../../engine/crates_rs/core_types/src/xi_diagnostic.rs) has two variants, `DiagnosticOnly` and `TieBreakerOnly`. |
> | `../math_spines/symbol_game_math_spine.md` (Parts II and III) | Not present at that path. A library certificate record for an archived `symbol_game_math_spine.md` exists under `library/coda_library/encyclopedia/library/certificates/`. The "proved consistent" statements below cite that absent file and were not rechecked. |
>
> Read the runtime sections (Runtime Shape, Symbol Game Workflow, Main Commands,
> Resuming) as a record of the earlier design. The packet lifecycle, local/global
> boundary discipline and authority boundary remain the design intent.


> [!IMPORTANT]
> **Canonical Symbol Game Theory Spine**
>
> The Symbol Game is the finite packet boundary between untrusted generation and Core authority.
> A model may propose. It may emit structured material. It may even emit certificate-shaped material. It is not the certifier.
>
> \[
> \boxed{
> \mathsf{Finite\ packet\ grammar} + \mathsf{total\ verifier} + \mathsf{packet\ fidelity} + \mathsf{family\ soundness} \Rightarrow \mathsf{failure\ is\ mechanically\ enumerable,\ repairable,\ and\ terminalizable.}
> }
> \]
>
> **Authority Boundary:** Symbol Game emits verifier evidence and terminal statuses. It does not directly mint Core authority.
>
> **Governance Rule:** symbol_game_math_spine.md is canonical. symbol_game_proof_ledger.md is archival only and non-admissible. Theory is closeable; implementation authority remains gated until conformance passes.

The Symbol Game is a Rust crate plus YAML prompt contract set for running auditable symbolic reasoning pipelines. The public stage convention is one-based: Stage 1 is the Compression Gate and Stage 8 is the Evidence Plan.

## Relationship to the engine

> **The Symbol Game is the first concrete finite packet realization of the engine at the GTFOC/GTFDA boundary.**

It began as a proof-of-concept for the larger Engine.

It does not attempt to make an LLM authoritative. It constrains the LLM into finite symbolic regimes where proposals become parseable traces. Those traces can then be checked locally, checked against the global packet boundary, repaired, refused, or lifted into a new symbolic context.

The Symbol Game exists because free-form LLM generation is too slippery for serious reasoning. Ordinary prose lets the model hide uncertainty in fluent language. The Symbol Game replaces that with:

```text
finite symbols
declared rules
typed packets
local validation
global boundary validation
mechanical checks
explicit evidence ceilings

```

In the full Engine, these same mechanisms become the basis for operator discovery, operator composition, lift validation, and reusable operator memory.

> You did not start with a grand machine. You got tired of LLM nonsense and discovered that symbols, boundaries, and validators make the nonsense measurable.

## Symbol Discipline

> **The Symbol Game is a finite-symbol forcing system: it compresses vague intent into declared symbols, rules, obstructions, operators, and terminal conditions before allowing prose or code generation.**

The Symbol Game is not a prompt-polishing system. Its core method is to force reasoning into a small declared symbolic alphabet before asking for construction, proof, or implementation.

Instead of asking:

```text
Build me a primal-dual solver in Rust.

```

the Symbol Game asks the model to operate inside a finite symbolic regime such as:

```text
symbols: a-z, 0-9, <, >, =
rules: declared separately
terms: finite strings over the symbol set
operators: admitted only by contract

```

This matters because natural language lets an LLM hide uncertainty inside fluent prose. A symbolic regime removes most of that escape space. The model must construct terms, propose operators, expose missing rules, and produce replayable artifacts.

The purpose is not to make the LLM "smart." The purpose is to constrain the interaction until reasoning becomes inspectable.

A symbolic state may later be interpreted as algebra, proof search, operator discovery, solver construction, or code generation, but the first move is always the same:

\[
\boxed{\text{replace vibes with finite symbols, typed rules, and replayable transitions.}}
\]

> The Symbol Game does not ask the model to solve from prose. It forces the model to emit symbolic traces that can be parsed, replayed, and mechanically checked.

## Local-to-Global Boundary Discipline

> The Symbol Game is not satisfied by local validity. A trace must remain green at the global packet boundary: same problem, same protected skeleton, same terminal target, same evidence ceiling.

The Symbol Game must distinguish local step validity from global packet validity.

A symbolic move may be locally valid:

```text
local_step_valid ✅

```

while still failing globally:

```text
global_boundary_valid ❌

```

Examples:

* a rewrite is syntactically valid but changes the problem
* a pivot is legal locally but violates feasibility
* a proof step follows from a constraint but targets the wrong objective
* a generated operator reduces one residual while silently mutating a protected skeleton
* a local certificate passes but cannot be composed with the whole run manifest

The Symbol Game therefore requires two gates:

```text
Local Gate:
  Is this step valid under the local symbolic rule?

Global Gate:
  Does this step preserve the declared problem packet, protected boundary, terminal target, and evidence ceiling?

```

A run may proceed only when both gates pass.

\[
\boxed{ \text{LocalGreen} \wedge \text{GlobalGreen} \Rightarrow \text{AdmissibleStep} }
\]

\[
\boxed{ \text{LocalGreen} \wedge \neg\text{GlobalGreen} \Rightarrow \text{BoundaryViolation} }
\]

### Token-Space Constraint

The Symbol Game constrains token space so the model has fewer ways to hide boundary violations in prose. Instead of:

```text
This suggests the solution is probably optimal...

```

it must emit something like:

```text
use<2*ub1+ub2>
derive<3x+2y<=10>
hit<10>
qed<try=opt>

```

Now the parser can ask:

```text
Does every symbol resolve?
Does every reference point to a declared packet field?
Does every local move preserve the global boundary?
Does the terminal claim follow?

```

> **Constrained symbols reduce expressive escape; local/global validation prevents fluent cheating.**

## Runtime Shape

```text
src/bin/
  run_proof_pipeline.rs     Mode 2 end-to-end proof pipeline
  run_operator_tower.rs     Mode 5 operator discovery
  run_genesis.rs            Mode 3 genesis/Nemotron workflow
  symproof.rs               interactive proof session

src/proof/
  proof_pipeline.rs         one-based Stage 1..8 orchestrator
  pipeline_run.rs           run manifest and stage records
  sn_encoder.rs             S(n) prompt context encoder

src/adapters/
  prompt_builder.rs         controller/template assembly
  prompt_router.rs          stage dependency routing
  parse_response.rs         stage response parsing/report handoff

src/generators/
  http_backend.rs           OpenAI-compatible HTTP backend
  file_backend.rs           canned stage_1.yaml..stage_8.yaml backend
  claude_backend.rs         file-exchange backend

src/evaluators, src/solvers, src/validators
  mechanical checks, scoring, schema validation, and authority gates

```

## YAML Contract Shape

Every active mode directory has the same stage inventory:

```text
controller.yaml
stage_1_compression_gate.yaml
stage_2_ideation.yaml
stage_3_audit.yaml
stage_4_l2_extraction.yaml
stage_5_mss_mu_evaluator.yaml
stage_6_adversarial.yaml
stage_7_countermodel.yaml
stage_8_evidence_plan.yaml

```

Mode-specific support files that are not stage templates live under `yaml/support/`.

## Stage Boundary Rule

The public stage ID, YAML filename, run artifact filename, CLI argument, manifest `stage_index`, and documentation name must agree. Zero-based public stage labels and split-stage aliases are not part of the live convention.

## S(n) Mechanics

`S(n)` is the symbolic context level tracked by the Symbol Game. It is separate from pipeline stage numbering.

> **Boundary rule:** `S(n)`is symbolic context level, not proof status, not evidence level, and not pipeline stage number. A pipeline may complete Stage 1 through Stage 8 without changing`S(n)`.

### Meaning

An `S(n)` state records:

* `level`: current symbolic level
* `generators`: declared symbols available at this level
* `terms`: constructed terms
* `obstructions`: unresolved failures or open classes
* `witnesses`: context witnesses that justify a lift

The pipeline may move through Stage 1 through Stage 8 without changing `S(n)`. A lift changes`S(n)` only when a validator or evaluator identifies missing structure that must be added.

### Encoding Modes

| Mode          | Use                                             |
| ------------- | ----------------------------------------------- |
| `full`        | include the full S(n) state and prior outputs   |
| `compressed`  | include compact state counts and recent context |
| `adversarial` | encode the problem as an obstruction packet     |

### Authority

S(n) encoding is a steering and provenance mechanism. It does not prove claims. The authority chain remains:

1. YAML and parser shape
2. validators and mechanical evaluators
3. external proof or empirical oracles

Stage 8 may propose what oracle is needed, but it cannot grant the oracle result itself.

## Symbol Game Modes

Modes change the domain interpretation of terms and contexts. They do not change the public stage convention.

### Active Modes

| Mode                       | Directory                              | Primary binary                  | Authority ceiling                                                                                      |
| -------------------------- | -------------------------------------- | ------------------------------- | ------------------------------------------------------------------------------------------------------ |
| Mode 1: Candidate Ideas    | `yaml/mode_1_candidate_ideas_proposer` | `symsys-pipeline`               | proposal and diagnostic only                                                                           |
| Mode 2: Proofer            | `yaml/mode_2_proofer`                  | `run_proof_pipeline`,`symproof` | theorem status only through external proof oracle                                                      |
| Mode 3: Nemotron/Genesis   | `yaml/mode_3_nemotron`                 | `run_genesis`                   | empirical result only through benchmark/test harness                                                   |
| Mode 4: Writer/Poet/Author | pending                                | pending                         | editorial quality only through rubric                                                                  |
| Mode 5: Operator Tower     | `yaml/mode_5_operator`                 | `run_operator_tower`            | admitted operator only through contract validation, mechanical checks, and operator-lattice validation |

## Operator Tower Boundary

Mode 5 may discover, test, and admit candidate operators, but the architecture document does not prove the operator-growth law.

The S(n) Generator Growth Law, minimal obstruction-separated operator tower, and operator compression theorem belong in the consolidated dependent spine:

```text
../math_spines/symbol_game_math_spine.md Part II

```

This architecture file only records where Mode 5 runs and what authority ceiling it has.

### Canonical Stage Table

| Stage | Template                        | Purpose                                                         |
| ----- | ------------------------------- | --------------------------------------------------------------- |
| 1     | `stage_1_compression_gate.yaml` | decide whether the seed can enter a finite grammar              |
| 2     | `stage_2_ideation.yaml`         | generate candidates within that grammar                         |
| 3     | `stage_3_audit.yaml`            | audit candidates for drift, smuggling, and imported assumptions |
| 4     | `stage_4_l2_extraction.yaml`    | convert prose candidates into typed finite structures           |
| 5     | `stage_5_mss_mu_evaluator.yaml` | run or specify the mechanical MSS-mu classification contract    |
| 6     | `stage_6_adversarial.yaml`      | search for countermodels and separating contexts                |
| 7     | `stage_7_countermodel.yaml`     | refine or deepen countermodel findings                          |
| 8     | `stage_8_evidence_plan.yaml`    | produce evaluator routing, oracle targets, and final ranking    |

### Backend Matrix

| Backend  | Configuration                                                | Use                                   |
| -------- | ------------------------------------------------------------ | ------------------------------------- |
| `http`   | `SYMGAME_LLM_ENDPOINT`,`SYMGAME_LLM_MODEL`,`SYMGAME_LLM_KEY` | local or cloud OpenAI-compatible APIs |
| `file`   | `--responses-dir`with`stage_1.yaml`through`stage_8.yaml`     | deterministic tests and replay        |
| `claude` | `--exchange-dir`                                             | file-exchange workflow                |

### Evidence Levels

| Level | Meaning                                     |
| ----- | ------------------------------------------- |
| F0    | conjecture or unsupported candidate         |
| F1    | LLM-attested candidate after audit          |
| F2    | mechanically checked result                 |
| F3    | formally proved by an external proof oracle |

No LLM stage can promote itself. Evidence upgrades are owned by validators, evaluators, or external oracles.

### AuthorityCeiling Reconciliation

Three definitions of `AuthorityCeiling`exist across the codebase. The canonical definition is from PO-CEIL-001 in`proof_obligations.md`:

| Canonical (PO-CEIL-001) | Runtime Architecture    | Rust source (mode.rs) |
| :---------------------- | :---------------------- | :-------------------- |
| ShapeOnly               | ShapeOnly               | Diagnostic            |
| LocalReplay             | LocalReplay             | BenchmarkHarness      |
| BoundaryChecked         | BoundaryChecked         | ContractValidator     |
| ExternalOracleRequired  | ExternalOracleRequired  | ProofAssistant        |
| EmpiricalOracleRequired | EmpiricalOracleRequired | EditorialRubric       |

The `mode.rs`enum conflates authority ceiling with operational mode. The canonical enum is the 5-level chain from PO-CEIL-001. Implementations must use this chain for ceiling comparisons and monotonicity checks. The`mode.rs` enum should be refactored to separate mode from ceiling in a future implementation sprint.

## Symbol Game Workflow

All current Symbol Game modes use the same public Stage 1 through Stage 8 convention.

| Stage | Key                       | Executor        | Output                                            |
| ----- | ------------------------- | --------------- | ------------------------------------------------- |
| 1     | `compression_gate`        | LLM             | finite grammar, admission, or refusal             |
| 2     | `ideation`                | LLM             | candidate derivations                             |
| 3     | `audit`                   | LLM             | KEEP/MAYBE/KILL-style audit and provenance checks |
| 4     | `l2_extraction`           | LLM             | typed finite/L2 candidate files                   |
| 5     | `mss_mu_evaluator`        | mechanical      | Exact/Survivor/Open classification and witnesses  |
| 6     | `adversarial`             | LLM plus checks | attempted countermodels and drift findings        |
| 7     | `countermodel_refinement` | LLM plus checks | refined countermodel search results               |
| 8     | `evidence_plan`           | LLM             | evaluator/oracle plan and final ranking           |

### Execution Path

1. A binary such as `run_proof_pipeline` receives a seed and selected backend.
2. The pipeline loads the selected mode directory from `yaml/`.
3. `controller.yaml` is prepended to the stage template.
4. Prior stage outputs are injected through canonical placeholders such as `{{STAGE_4_OUTPUT}}`.
5. The generator backend returns YAML, or the file backend reads `stage_N.yaml`.
6. Parsers and validators gate the output before the next stage.
7. `PipelineRun`records one-based`stage_index`values and`runs/{run_id}/stage_N.yaml` paths.

### Main Commands

```bash
cargo run -j 1 --bin run_proof_pipeline -- \
  --seed "Prove LP duality for bounded polyhedra" \
  --backend file \
  --responses-dir runs/test_fixtures

```

```bash
cargo run -j 1 --bin run_operator_tower -- \
  --domain "linear_algebra" \
  --gap "projection operator" \
  --max-iterations 3

```

```bash
cargo run -j 1 --bin symsys-pipeline --features legacy-pipeline -- \
  generate-prompt --stage 4 \
  --input stage_3_response.yaml \
  --stage3-output stage_3_response.yaml \
  --yaml-dir yaml/mode_2_proofer

```

### Resuming

`run_proof_pipeline --resume-from N`uses the public one-based stage number. Use`--resume-from 1` to start from the beginning.

## Packet Lifecycle

Every interaction follows this lifecycle:

```text
Seed → Parse → Local Validate → Global Boundary Check → Fidelity Check → Terminalize → [Operator Extract]

```

### 1. Seed Intake

A seed is a typed request: a natural-language prompt compiled into a finite typed schema with family, instance, carrier, constraints, protected boundary, terminal target, evidence ceiling, oracle policy, and allowed transforms.

### 2. Realization (Parse)

The realization functor `η_SG#`maps raw LLM output to`TypedCorePacket + F`(success or typed refusal). This is total-or-refusing, grammar-preserving, ceiling-preserving, and cannot create authority. See`../math_spines/symbol_game_math_spine.md` Part III "Realization Functor Boundary".

### 3. Local Validation

The local replay checker `L_Γ(x,P)`verifies every step uses an admitted local rule and every transition is replayable. Failure produces`LocalInvalid`.

### 4. Global Boundary Check

The global boundary verifier `V_Γ(x,P)`checks that the packet preserves the declared problem, protected skeleton, terminal target, evidence ceiling, and family invariants. A packet that is locally valid but globally invalid is a`BoundaryViolation`.

### 5. Fidelity Check

The fidelity predicate `F(s,P)`verifies task identity, constraint, protected boundary, terminal target, evidence ceiling, oracle policy, and allowed transform preservation between the seed and the packet. See`../math_spines/symbol_game_math_spine.md` Part III §1.4.

### 6. Terminalization

The terminalizer `τ_Γ` maps the combined validator reports to exactly one terminal status:

| Terminal     | Meaning                                           |
| :----------- | :------------------------------------------------ |
| Certificate  | All checks passed within declared scope           |
| Refusal      | Grammar, type, law, budget, or boundary violation |
| Repair       | Close enough for deterministic repair             |
| OracleNeeded | Requires external prover/solver/oracle            |

The concrete terminalizer policy table (first-match, 8 rows) is proved consistent in `../math_spines/symbol_game_math_spine.md` Part III §3.3.

### 7. Operator Extraction (Mode 5)

When a pipeline run resolves an obstruction, the resolution is classified into one of five operator classes (E/I/C/R/M) by the priority classifier. Admitted operators are stored in the operator registry for reuse.

## Operator Algebra

The Symbol Game produces a conditionally composable and compressible fixed-layer operator algebra. Full theory and proofs are in `../math_spines/symbol_game_math_spine.md` Part II §§3--11 and Part III §§5--6. Full inter-layer compression remains open.

### Five Classes

| Class                   | Action            | Phi Effect | Role          |
| :---------------------- | :---------------- | :--------- | :------------ |
| E (Exact Repair)        | `x → x + d₀α`     | Preserved  | Gauge freedom |
| I (Quotient Isometry)   | Permutes Q¹       | Preserved  | Symmetry      |
| C (Context Embedding)   | `x → ρ(c)(x)`     | May change | Diagnostic    |
| R (Residual Projection) | `x → x - d₀α*`    | Computes   | Localization  |
| M (Mutation)            | Undeclared damage | Damaged    | Refused       |

### Composition and Compression

Admissible operators compose without producing mutations. Under declared rewrite table and deterministic TieR, any word in {E,I,C,R} compresses to canonical form `E? ∘ I? ∘ C? ∘ R?` of length ≤ 4. Key rules: E∘E=E, R∘R=R, R∘E=R, I∘E=E'∘I (with transport witness).

### Lift Boundary

A lift is forced when a context embedding produces a witness that no existing E or I can resolve. The five-class structure is invariant across lifts; only the carrier and operator instances change.

## Integration Surface

The Symbol Game integrates with `sentinel_ai`as an invisible validation pipeline. Full integration architecture is in`07_sentinel_ai_integration.md`.

### Data Flow

```text
User Prompt → [Intake] → [Packet Compiler] → [LLM Generator] → [Validator Pipeline]
                                                                     ↓
              User Response ← [Response Decoder] ← [Terminal Status] ← [Repair Loop?]

```

### Key Integration Points

| Component          | Location                        | Role                                      |
| :----------------- | :------------------------------ | :---------------------------------------- |
| Packet Compiler    | symbol_game::adapters           | Compiles prompts into constrained packets |
| Validator Pipeline | symbol_game::evaluators         | Runs 8-stage validation                   |
| Operator Memory    | symbol_game::lifts + ::policies | Stores/retrieves admitted operators       |
| Immune System      | symbol_game::health             | Suppresses known-bad patterns             |
| Response Decoder   | sentinel_ai::decoders           | Maps terminals to confidence labels       |
| Ranking Graph      | sentinel_ai::ranking            | Routes by historical performance          |

### Confidence Labels

The user sees confidence labels derived from terminal status and authority ceiling:

| Terminal + Ceiling            | User Label     |
| :---------------------------- | :------------- |
| Certificate + BoundaryChecked | Verified       |
| Certificate + ShapeOnly       | HighConfidence |
| Repair succeeded              | BestEffort     |
| OracleNeeded                  | CannotVerify   |
| Refusal                       | Refused        |

## Evidence Level Flow

Packets progress through evidence levels as they pass validation stages:

```text
F0 (conjecture) → F1 (LLM-attested, post-audit) → F2 (mechanically checked) → F3 (externally proved)

```

No pipeline stage can self-promote. Evidence upgrades require:

* F0→F1: Stage 3 audit pass
* F1→F2: Stage 5 MSS-mu mechanical check pass
* F2→F3: External proof oracle acceptance

The evidence ceiling declared by the seed caps the maximum achievable level.

---

## 14. Research Paper & Documentation Repair Protocol (CEC-PFP-000)

### 14.1 The Documentation Degradation Defect

As research codebases evolve rapidly across multi-agent sprints, technical documents and academic monographs frequently degrade into one of three defect modes:

```mermaid
graph TD
    D1["Defect 1: Monolithic Bloat<br/>(100KB+ files repeating identical formula sheets)"]
    D2["Defect 2: Semantic Laundering<br/>(Calling speculative analogies 'theorems')"]
    D3["Defect 3: Broken Lineage<br/>(Silently deleting old claims without trace ledgers)"]
    
    Fix["Paper Repair Protocol (CEC-PFP-000)<br/>- Factor into focused leaves <= 150 lines<br/>- Examiner Theoretical Minimum format<br/>- Non-destructive hash-bound archival"]
    
    D1 --> Fix
    D2 --> Fix
    D3 --> Fix
```

### 14.2 The Four-Step Repair Sequence

When repairing an obsolete, bloated, or fragmented research monograph, the agent must execute the **Four-Step Repair Sequence**:

#### Step 1: Factoring & Deduplication
* Identify and remove exact text duplicates.
* Separate normative definitions from historical planning drafts and research quarantine notes.
* Partition monolithic text dumps into focused, progressively numbered leaf documents (<= 300 lines).

#### Step 2: Claim Scoping & Examiner Formatting
* Convert informal prose claims into formal Examiner Quad-Elements:
  1. **Invariant:** The exact formal statement.
  2. **Boundary:** The carrier and hypotheses under which it holds.
  3. **Witness:** The computational receipt or certificate deciding truth.
  4. **Falsifier:** The counterexample that breaks it.
* Replace forbidden hyperbole verbs (un-fenced claims of certitude or global scope) with claim-disciplined verbs (`supports`, `is consistent with in this toy setting`).

#### Step 3: Evidence Reconciliation & Crosswalking
* Map every claimed theorem to a concrete entry in the formal encyclopedia card catalog (ENC-NNNN).
* Generate machine-readable extraction manifests asserting 100% coverage with zero unmapped theorems.

#### Step 4: Non-Destructive Archival
* Never delete historical technical insights blindly.
* Preserve original commit hashes, git object SHAs, and legacy custody ledgers so past iterations remain completely recoverable from git history.

<!-- source: 05_pfp_and_adversary_swarm_system_design.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Proposal Fidelity Protocol (PFP) & Adversary Base Swarm System Design"
kind: design-document
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - adversary
  - pfp
  - education/documentation/004_oepfp
last_verified: 2026-10-20
verification_scope: object names checked against tracked Python, Rust and YAML; design content not re-derived
---

# 05. Proposal Fidelity Protocol (PFP) & Adversary Base Swarm System Design

**AuthorityEffect:** `None`  
**Domain Location:** `education/documentation/004_oepfp/docs/05_pfp_and_adversary_swarm_system_design.md` (formerly under strand `030_...`)  
**Governing Rules:** [`.agents/rules/genesis/rl_genesis_and_sn_architecture_discipline.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/genesis/rl_genesis_and_sn_architecture_discipline.md), [`.agents/rules/architecture/rl_clean_architecture_and_subsystem_governance.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/architecture/rl_clean_architecture_and_subsystem_governance.md)  
**Architectural Specification:** [`06_prompt_packet_stage_synthesis.md`](06_prompt_packet_stage_synthesis.md)  
**Associated Epic Saga:** `SAGA-OE-ADVERSARY-PFP-DESIGN-001` (its file `saga_oe_adversary_pfp_and_base_swarm_system_design.md` is not present at the 2026-10-20 pin; the current Adversary planning file is [epic_oe_adversary_consolidated_residual_plan.md](../../../../product_planning_office/plans/epics/oeadversary/epic_oe_adversary_consolidated_residual_plan.md))  

> **Current-source status (2026-10-20, pin `c419cc6beb`).** This is a design document. Most objects it specifies are proposed, not implemented. A word search of tracked `*.py`, `*.rs`, `*.yaml`, `*.json`, `*.toml` and `*.lean` files found:
>
> | Object in this page | Status at the pin |
> | --- | --- |
> | `PfpModeCluster` and the five clusters with their mode lists | Implemented: [modes.py](../../../../pfp/domain/types/modes.py) line 15 and [mode_catalog.yaml](../../../../pfp/infrastructure/yaml/modes/mode_catalog.yaml). Cluster II is named "Internal Steering" in code, not "Internal & Attention Steering". The mode record is `PfpModeCatalogEntry` with `PfpVerifierContract`; there is no class named `PfpMode`. |
> | `PfpPrompt` | A class of this name exists in [pfp_runtime.py](../../../../pfp/domain/contracts/pfp_runtime.py) line 33, with different fields (system/user text and response schema). The `prompt_id`/`generation_id`/`sub_prompts`/`prompt_type` record in section 3.2.1 is proposed. |
> | `PfpPromptType`, `PfpStage`, `PfpGate`, `PfpPacket`, `AdversaryBoutSession`, `AdversaryPanelCast`, `IntelligenceDigestionPipeline`, `ThesisProposal`, `gauge_breaker_interrogation_gate` | No definition found. Proposed. |
> | Five-stage `PfpStage` enum in section 3.2.4 | Not the runtime. The public runtime has 11 numbered stages ([controller.yaml](../../../../pfp/infrastructure/yaml/stages/controller.yaml)); the finite-QM research workflow has six (P0 to P5). |
> | Dashboard values (`Phi_1 [0.942]`, `Gamma_2 [0.018]`, `Xi [0.003]`, "124 ingested traces") | Illustrative mock-up values, not output of any run. PFP metrics are exact rationals ([10](10_functional_metric_ownership.md)), so decimal displays like these are not what the host emits. |
> | `stealth_cochain_tuple` as exact rationals `[Phi_1, Gamma_2, Xi]` | Proposed. In Rust, `Xi` is a diagnostic carrying an `f64` display value and a separate certified representation ([xi_diagnostic.rs](../../../../engine/crates_rs/core_types/src/xi_diagnostic.rs)); it is not a third exact cochain value. |

---

## 1. Conclave Principles & Inviolable Invariants

1. **Manuscripts Don't Burn («Рукописи не горят»):**
   - Formal mathematical truths, exact rational cochains, and verified kernels are conserved across all refactorings and migrations.
2. **Cowardice is the Most Terrible Vice («Трусость — самый страшный порок»):**
   - Silent skips, unverified assumptions, and sycophantic passes are strictly forbidden. A typed refusal is a first-class mathematical success over vanity.
3. **Freshness is Only One: The First, and It Is Also the Last («Свежесть бывает только одна»):**
   - Stale test passes and unverified mocks convey zero authority. Every candidate must pass fresh deterministic host checks.

---

## 2. Executive Summary & Architectural Scope

This design document establishes the joint object model, topology wireframes, and step-by-step execution protocol unifying:
1. **The Proposal Fidelity Protocol (PFP)**: The mathematical referee inside the Symbol Game (`core_symbol_game` / `operations.domain.cicd`), responsible for turn validation, stealth cochain extraction ($\Phi_1, \Gamma_2, \Xi$), RFC 8785 canonical JSON envelope verification, and fail-closed gate arbitration.
2. **The Adversary Base Swarm**: The dialectical cognitive architecture (`adversary`), responsible for 7-Act dialectic bouts, persona panel casting (Adversary, Gauge Breaker, Defect Hunter, Scope Guard, Syntax Prefilter, Backdoor Auditor, Master, Primal Dual), adaptive stability detection, and intelligence digestion.

```
┌──────────────────────────────────────────────────────────────────────────────────────────────────┐
│                                SYSTEM ARCHITECTURE TOPOLOGY WIREFRAME                            │
└──────────────────────────────────────────────────────────────────────────────────────────────────┘

        PROPOSAL FIDELITY PROTOCOL (PFP)                      ADVERSARY BASE SWARM ENGINE
    ┌──────────────────────────────────────┐            ┌─────────────────────────────────────────┐
    │  Object A: Proposal Envelope (RFC8785)│            │   Adversary Dialectic Swarm Runtime        │
    │  ┌────────────────────────────────┐  │            │   ┌──────────────────────────────────┐  │
    │  │ Header: Candidate OID & Turn   │  │            │   │ 7-Act Bout Orchestrator          │  │
    │  │ Payload: State & Action Delta  │  │            │   │ - Act 1: Thesis / Proposal       │  │
    │  │ Cochains: Phi_1, Gamma_2, Xi   │  │            │   │ - Act 2: Interrogation (Gauge Breaker)│  │
    │  └────────────────────────────────┘  │            │   │ - Act 3: Antithesis (Defect Hunter)   │  │
    └──────────────────┬───────────────────┘            │   │ - Act 4: Execution (Scope Guard)    │  │
                       │                                │   │ - Act 5: Falsification (Backdoor Auditor)│  │
                       ▼                                │   │ - Act 6: Synthesis (Master)      │  │
    ┌──────────────────────────────────────┐            │   │ - Act 7: Verdict (Adversary)        │  │
    │  PFP Gate Referee Engine             │            │   └─────────────────┬────────────────┘  │
    │  ┌────────────────────────────────┐  │            └─────────────────────┼───────────────────┘
    │  │ Gate 1: UTF-8 & Schema Check   │  │                                  │
    │  │ Gate 2: Cochain Exactness      │  │◄─────────────────────────────────┘
    │  │ Gate 3: L1 Attention Bounds    │  │  PFP Proposal Input & Witness Validation
    │  │ Gate 4: Zero-BOM Cleanliness   │  │
    │  └────────────────┬───────────────┘  │
    └───────────────────┼──────────────────┘
                        │
                        ▼
    ┌──────────────────────────────────────┐
    │  Local CI Execution Receipt (v3)     │
    │  - Receipt SHA256 & Verdict          │
    │  - AuthorityEffect: None             │
    └──────────────────────────────────────┘
```

---

## 2. System Interface & UI/CLI Wireframe

### 2.1 Terminal & Web UI Wireframe Layout

```
+---------------------------------------------------------------------------------------------------+
| SENTINEL PFP & ADVERSARY SWARM OPERATIONAL DASHBOARD                                     [MODE: LIVE] |
+---------------------------------------------------------------------------------------------------+
| [PROPOSAL ENVELOPE]               | [ADVERSARY 7-ACT DIALECTIC BOUT ENGINE]                          |
| Candidate OID: sha256:e157...361c | Active Bout ID: bout_20261006_001                            |
| Turn Index   : 42                 | Stage          : Act 3 - Antithesis (Defect Hunter)                |
| Status       : PENDING_REFEREE    | Dialectic State: GAUGE_BREAK_DETECTED                         |
|                                   |                                                               |
| Stealth Cochains Extracted:       | Swarm Panel Status:                                         |
|  - Phi_1 (Primitive) : [0.942]    |  - Adversary    [LEAD]      : Evaluating Synthesis           |
|  - Gamma_2 (Boundary): [0.018]    |  - Gauge Breaker  [AGITATOR]  : Gauge Break Falsified           |
|  - Xi      (L1 Attn) : [0.003]    |  - Defect Hunter  [SATIRIST]  : Injecting Counter-Examples      |
|                                   |  - Scope Guard  [EXECUTIONER]: Hardened Witness Verified         |
| Gate Referee Audit:               |  - Backdoor Auditor  [DESTROYER] : 0 Deadlocks Found              |
|  [PASS] Gate 1: Schema Integrity  |                                                               |
|  [PASS] Gate 2: Cochain Exactness | Intelligence Digestion Pipeline:                              |
|  [PASS] Gate 3: L1 Attention Bound|  - Ingested Traces : 124                                     |
|  [PASS] Gate 4: Zero-BOM Clean    |  - Digestion Rate  : 100% Deterministic                       |
+---------------------------------------------------------------------------------------------------+
| LOG TERMINAL RECEIPT OUTPUT                                                                       |
| > PFP_ENVELOPE_VERIFIED: sha256:a91f...                                                           |
| > ADVERSARY_BOUT_SYNTHESIS: Verdict = PASS_WITH_ADVISORY (AuthorityEffect: None)                    |
+---------------------------------------------------------------------------------------------------+
```

---

## 3. PFP Top-Level Object Schemas & Formal Definitions

This section provides the rigorous, non-slop mathematical and structural specification of the Proposal Fidelity Protocol (PFP) objects and their transformation algebra.

```
┌──────────────────────────────────────────────────────────────────────────────────────────────────┐
│                             PFP FORMAL OBJECT TRANSFORMATION WIREFRAME                           │
└──────────────────────────────────────────────────────────────────────────────────────────────────┘

   Raw Input Packet P (Raw Text / ASCII)
              │
              ▼
   Template Mapping: P ──► P* (Root Prompt with Template & Generation ID)
              │
              ├──────► Sub-Prompt Tree Extraction: P* ──► { P*_{sub ij} } (Parent-Child Prompt Graph)
              │
              ▼
   Stage Traversal Loop: (P*, S_k, M) ──► Prompt Response R_k
              │
              ▼
   Swarm Character Gate Adapter: PfpGate(P*, R_k) ──► Swarm Persona Evaluation
              │
              ▼
   Canonical RFC 8785 Envelope: PfpPacket(P*, R_k, Receipts)
```

### 3.1 Formal Transformation Rules & Primitives

1. **Raw Input Packet $P$**:
   - **Definition**: The lowest-level input representation entering the system.
   - **Structure**: Unformatted raw text character sequence decoded from binary payload bytes via ASCII / UTF-8. Zero initial assumptions regarding syntax or JSON structure.

2. **Template Expansion $P \rightarrow P^\star$**:
   - **Definition**: The transformation mapping raw packet $P$ into root prompt $P^\star$.
   - **Formula**: $P^\star = \text{InjectTemplate}(P, \text{PromptTemplate}, \text{GenerationID})$.
   - **Properties**: Encloses raw input within the system prompt template, assigning a unique generation ID and lineage metadata.

3. **Sub-Prompt Graph Extraction $P^\star \rightarrow \{ P^\star_{\text{sub } ij} \}$**:
   - **Definition**: Decomposition of root prompt $P^\star$ into a tree or Directed Acyclic Graph (DAG) of child sub-prompts.
   - **Indexing**: Each sub-prompt $P^\star_{\text{sub } ij}$ carries parent reference $P^\star$, shared generation ID, depth index $i$, and sibling index $j$.
   - **Extraction Process**: Evaluates $P^\star$ via LLM or deterministic parser to extract explicit child sub-prompts $P^\star_{\text{sub } ij}$ with familiar parent-child relationships.

4. **Stage Sequence $S = (S_1, S_2, \dots, S_n)$ & Response Mapping $(P^\star, S_k) \rightarrow R_k$**:
   - **Definition**: An ordered tuple of execution stages through which prompt $P^\star$ (or sub-prompt $P^\star_{\text{sub } ij}$) is evaluated.
   - **Response $R_k$**: For each stage $S_k$, execution yields a typed response $R_k$ containing evaluation findings, cochain outputs, or proof attempts.

5. **Operational Mode $M$ (`PfpMode` / `PfpModeCluster`)**:
   - **Definition**: The operational modality governing evaluation rules, substrate binding, and verifier contracts across the Symbol Game.
   - **Structure**: Selected from the 20 Canonical Play Modes (`mode_01` to `mode_20`) organized into 5 Mode Clusters (`Cluster I: Carrier & Representation`, `Cluster II: Internal Steering`, `Cluster III: Group & Cochain Structure`, `Cluster IV: Dialectical & Adversarial`, `Cluster V: Foundational Mechanization`).
   - **Fields**: `mode_id` (1–20), `name`, `cluster`, `core_mechanism`, `substrate`, `paper_reference`, `verifier_contract` (`verifier_type`, `fail_closed`).

6. **Swarm Character Gate Adapter (`PfpGate`)**:
   - **Definition**: The character adapter interface bridging stage response $R_k$ and prompt $P^\star$ to specific Adversary Swarm persona characters.
   - **Adapter Target**: Maps evaluation tasks to panel character roles (Gauge Breaker agitator, Scope Guard executioner, Defect Hunter satirist, Adversary referee).

7. **Wire Envelope Packet (`PfpPacket`)**:
   - **Definition**: Canonical RFC 8785 JSON container packaging prompt $P^\star$, response $R_k$, stealth cochains ($\Phi_1, \Gamma_2, \Xi$), and cryptographic receipts.

---

### 3.2 Object Field Schemas

### Object 3.2.1: `PfpPrompt` ($P^\star$)
- **Fields**:
  - `prompt_id`: Unique UTF-8 identifier string (`sha256:...`).
  - `generation_id`: Lineage ID linking root prompt $P^\star$ to child sub-prompts $P^\star_{\text{sub } ij}$.
  - `prompt_text`: Template-expanded prompt text.
  - `parent_id`: `None` for root $P^\star$; parent `prompt_id` for child sub-prompt $P^\star_{\text{sub } ij}$.
  - `sub_prompts`: List of child `PfpPrompt` instances forming the prompt tree.
  - `prompt_type`: Reference to `PfpPromptType`.

### Object 3.2.2: `PfpPromptType` (Enum)
- **Variants**:
  - `THEORY_PROOF`: Formal proof step or Lean 4 cochain assertion.
  - `DEFORMATION_REWRITE`: Symbol rewrite or 2-step cochain transformation ($\Phi_1 \rightarrow \Gamma_2$).
  - `GATE_VERIFICATION`: Local CI gate rule audit request.
  - `SWARM_TACTIC`: High-level dialectic bout directive for the Adversary swarm.

### Object 3.2.3: `PfpMode` & `PfpModeCluster`
- **Five Mode Clusters**:
  - `Cluster I: Carrier & Representation` (Modes 01, 02, 06, 15)
  - `Cluster II: Internal & Attention Steering` (Modes 03, 04, 05)
  - `Cluster III: Group & Cochain Structure` (Modes 07, 08, 12, 13)
  - `Cluster IV: Dialectical & Adversarial` (Modes 10, 11, 14, 16, 17, 20)
  - `Cluster V: Foundational Mechanization` (Modes 09, 18, 19)
- **`PfpMode` Record**: `mode_id` (1–20), `name`, `cluster`, `core_mechanism`, `substrate`, `paper_reference`, `rules`, `entry_preconditions`, `winning_condition`, `failure_condition`, `verifier_contract` (`verifier_type`, `fail_closed`).

### Object 3.2.4: `PfpStage` ($S_k$)
- **Variants**:
  - `1_RAW_PACKET_INGESTION`: Decoding raw ASCII packet $P$.
  - `2_TEMPLATE_AND_SUBPROMPT_TREE_BUILD`: Constructing $P^\star$ and sub-prompt tree $\{ P^\star_{\text{sub } ij} \}$.
  - `3_STAGE_TRAVERSAL_AND_RESPONSE`: Dispatching prompts through stage sequence $S$ to collect responses $R_k$.
  - `4_SWARM_GATE_ADAPTER_AUDIT`: Adapting $P^\star$ and $R_k$ through `PfpGate` character evaluators.
  - `5_CANONICAL_ENVELOPE_FINALIZATION`: Packaging into RFC 8785 `PfpPacket` with signed execution receipt.

### Object 3.2.5: `PfpGate` (Swarm Character Adapter)
- **Fields & Methods**:
  - `gate_id`: Adapter identifier (e.g., `gauge_breaker_interrogation_gate`).
  - `disposition`: `REQUIRED` | `ADVISORY` | `QUARANTINED`.
  - `character_persona`: Assigned persona operator.
  - `evaluate_stage_response(prompt: PfpPrompt, response: PfpResponse) -> GateEvaluationV1`.

### Object 3.2.6: `PfpPacket` (Canonical Wire Envelope)
- **Fields**:
  - `packet_id`: SHA-256 digest of RFC 8785 canonical JSON bytes.
  - `root_prompt_id`: ID of root prompt $P^\star$.
  - `turn_index`: Discrete integer turn counter.
  - `stealth_cochain_tuple`: Exact rational array `[Phi_1, Gamma_2, Xi]`.
  - `responses`: List of stage responses $R_k$.
  - `signature_receipt`: Embedded execution receipt digest (`CORE_LOCAL_CI_RECEIPT_SHA256=...`).

---

---

## 4. Adversary Swarm System Breakdown

### Object 4.1: `AdversaryBoutSession` (Dialectic Engine)
- **Role**: Manages the 7-Act dialectic workflow for hypothesis stress-testing.
- **Acts**:
  1. `ThesisProposal`: Initial proposal presentation (`PfpPrompt`).
  2. `Interrogation`: Gauge Breaker stress tests boundary conditions.
  3. `Antithesis`: Defect Hunter constructs adversarial counter-examples.
  4. `Execution`: Scope Guard runs deterministic verifiers / Rust crates.
  5. `Falsification`: Backdoor Auditor audits for silent skips or fake proofs.
  6. `Synthesis`: Master synthesizes refined claim.
  7. `Verdict`: Adversary issues final typed receipt.

### Object 4.2: `AdversaryPanelCast` (Persona Operators)
- **Role**: Bounded context persona operators executing discrete audit roles.

### Object 4.3: `IntelligenceDigestionPipeline` (Trace Ingestion)
- **Role**: Collects execution receipts, runs obstruction hunters, and archives digested runs.

---

## 4. Claim Hygiene Summary

1. **What it supports:** Defines the architectural layout, object schemas, wireframe interfaces, and 7-Act dialectic pipeline unifying PFP and Adversary Swarm.
2. **What it does not support:** Does not self-certify compliance through markdown prose alone; runtime execution requires verified Python/Rust test suites.
3. **Narrowest defensible claim:** This design document provides the canonical specification and object model for step-by-step implementation of PFP and Adversary Swarm.
4. **Next test needed:** Object-by-object walkthrough and unit test coverage in `adversary` and `operations`.

<!-- source: 06_prompt_packet_stage_synthesis.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Semiotic & Architectural Synthesis: Prompt, Packet, Stage, and Mode"
kind: architectural-monograph
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp
  - education/documentation/004_oepfp
last_verified: 2026-10-20
verification_scope: mode catalog, envelope fields, terminal statuses and estate paths checked against source; no test run
---

# 06. Semiotic & Architectural Synthesis: Prompt, Packet, Stage, and Mode

**AuthorityEffect:** `None`  
**Governing Laws:** Two Boxed Laws of $S(n)$, Four-Object Lifecycle, Fail-Closed Verifier Architecture  
**Sponsoring Bodies:** Swarm Developer, Adversary Red Team, Governance Symbol Game, Semiotic & Rewrite Special Triad  

---

## 1. Executive Summary & Epistemic Demarcation

In the Proposal Fidelity Protocol (PFP v0.2) and the broader Symbol Game architecture, severe category errors arise when the distinct concepts of **Prompt**, **Packet**, **Stage**, and **Mode** are conflated.

Such conflation degrades mathematical rigor and compromises security boundaries:
- If a **Prompt** is treated as a **Packet**, untrusted natural language is mistakenly granted structural authority without fail-closed schema validation.
- If a **Packet** is treated as a **Stage**, a single ephemeral wire envelope is mistaken for a discrete epistemic stratum in the Postnikov obstruction tower.
- If a **Stage** is treated as a **Mode**, an ontological derivational level ($S(n)$) is collapsed into a mere surface-level presentation dialect (Modes 01–20).

This document establishes the precise mathematical, semiotic, and architectural demarcations separating these four entities, records the authoritative anti-pattern catalogue (Adversary Audit), and fixes the file custody taxonomy under `030_the_symbol_game_proposal_fidelity_protocol_pfp` (now `004_oepfp`).

> **Current-source corrections (2026-10-20, pin `c419cc6beb`).**
>
> 1. **Paths.** Strand `030_the_symbol_game_proposal_fidelity_protocol_pfp` is now `education/documentation/004_oepfp`. The prompt, packet, stage and mode assets in the matrix below live in the PFP application, not in this strand: [prompts](../../../../pfp/infrastructure/yaml/prompts/README.md), [schemas](../../../../pfp/infrastructure/yaml/schemas/README.md), [fixtures](../../../../pfp/infrastructure/yaml/fixtures/README.md), [stages](../../../../pfp/infrastructure/yaml/stages/controller.yaml), [modes](../../../../pfp/infrastructure/yaml/modes/mode_catalog.yaml) and [gates](../../../../pfp/infrastructure/yaml/gates/README.md). `packetization/` has no current directory; `001_genesis` and `002_s_n` are now `001_oegen` and `002_oesn`.
> 2. **Mode clusters.** The cluster list in section 3.4 did not match the catalog; the corrected table is in that section.
> 3. **Envelope v2.** The six slots in section 3.2 are the fields of the Pydantic `PacketEnvelope` ([packets.py](../../../../pfp/domain/prompts/packets.py) line 26), which also carries `version`, `envelope_hash` and `authority_effect`. Its hash uses `json.dumps(sort_keys=True)`, which the module docstring calls "RFC 8785 style"; it does not apply JCS number rules. The YAML contract [packet_envelope_v2.schema.yaml](../../../../pfp/infrastructure/yaml/schemas/packet_envelope_v2.schema.yaml) is a different record with 18 required fields. PacketCodec, the symbol-game sealer, is a third producer: NFC, then the marker `core-canonical-v1`, then bare SHA-256. RFC 8785 is implemented separately in [jcs.rs](../../../../engine/crates_rs/core_symbol_game_runtime/src/jcs.rs). The matrix row and the diagram below still print the older "RFC 8785" label; that label is historical wording on this page. See [01](01_digest_and_canonical_serialization.md) for the producer table. Rechecked 2026-10-22 at pin `305b9690`.
> 4. **Stages.** The public pipeline is numbered 1 to 11, not 0 to 8 ([controller.yaml](../../../../pfp/infrastructure/yaml/stages/controller.yaml), `public_stage_count: 11`). A pipeline stage is not an $S(n)$ stage.
> 5. **Terminals.** The diagram's "8 canonical outcomes" is out of date. `TerminalStatus` in [result.py](../../../../pfp/domain/kernel/result.py) has 10 values, and [terminal_routing.json](../../../../pfp/infrastructure/yaml/stages/terminal_routing.json) maps them onto 5 routing terminals: `CheckPassed` (Exact, Verified, VerifiedWithResiduals), `RequiresLift` (StabilizedSurvivor, NeedsExternalOracle), `Refusal` (OpenObstruction, BlockedByEvidence, InfrastructureFailure), `Refused` (Refused) and `BudgetUnknown` (BudgetExhausted).
> 6. **Two Boxed Laws and $s_n$.** Section 3.3 is corrected below against the governing rule `rl_genesis_and_sn_architecture_discipline.md`.

---

## 2. Four-Axis Disambiguation Matrix

| Concept | Ontological Status | Carrier Substrate | Authority & Validity | Semiotic Role (Peirce) | Primary Estate Path |
|---|---|---|---|---|---|
| **Prompt** | Stimulus / Task Framing | Natural language, markdown, Jinja templates | `AuthorityEffect: None`. Strictly unverified external input to stochastic oracles. | *Signifier / Interpretant* (Unconstrained framing) | `pfp/infrastructure/yaml/prompts/`, this strand's `rewriting/` |
| **Packet** | Syntactic Wire Transport | Canonical JSON LF (RFC 8785), typed YAML schemas, or AST trees | `AuthorityEffect: None` for candidates; `AuthorityEffect: Verified` only upon host receipt. | *Representamen* (Structured carrier) | `yaml/schemas/`, `yaml/fixtures/` (former `packetization/` absent) |
| **Stage** | Epistemic Stratum in Tower | Postnikov tower level $S(n)$, obstruction state $s_n$, history $H_n$ | Formally bounded by the Two Boxed Laws. Retraction invariant $r_N(u_N(x)) = x$. | *Object* (Mathematical state of derivation) | `yaml/stages/` (pipeline), `002_oesn/`, `001_oegen/` ($S(n)$) |
| **Mode** | Presentation / Alphabet Dialect | Restricted grammar start, token alphabet, wire profile | Pure syntax filter; does not alter underlying carrier set or semantic invariants. | *Code / Medium* (Syntactic channel constraints) | `yaml/modes/` |

---

## 3. Deep Domain Definitions

```mermaid
graph TD
    subgraph "External Stimulus"
        PR["Prompt (prompts/)<br/>Authority: None<br/>Language: Prose / Template"]
    end

    subgraph "Rewriting & Boundary Compiler"
        RW["Prompt Rewriting (rewriting/)<br/>Relational Normal Forms & AST Diffs"]
    end

    subgraph "Syntactic Wire Boundary"
        PK["Candidate Packet (packetization/)<br/>Envelope v2 (RFC 8785)<br/>Authority: None (Candidate Only)"]
    end

    subgraph "Host Verification Gate"
        GT["Gate / Verifier (gates/, schemas/)<br/>Fail-Closed Exact Checker"]
        RC["Verification Receipt<br/>Authority: Verified / Refused<br/>Terminals: 8 Canonical Outcomes"]
    end

    subgraph "Epistemic Tower Evolution"
        ST["Stage n in S(n) (stages/)<br/>Obstructions: s_n<br/>History: H_n"]
        ST1["Stage n+1 in S(n)<br/>Section Lift u_N / Retraction r_N"]
    end

    PR --> RW
    RW --> PK
    PK --> GT
    GT --> RC
    RC --> ST
    ST -->|If s_n = 0 and audited| ST1
```

### 3.1 Prompt: The Untrusted Stimulus
A **Prompt** ($A_{\text{stimulus}}$) is an unverified input presented to a stochastic generative model (LLM) or human actor.
- **Authority:** Strictly `None`. Generating a string is not evaluating it, and evaluating a string is not admitting it.
- **Form:** Markdown instructions, template strings, role directives, few-shot examples.
- **Contract:** Prompts may declare expected containment hierarchies (`PromptPacketV0_1`), expansion trees, and slot schemas, but the prompt itself can never execute state transitions or certify mathematical claims.
- **Anti-Pattern:** Embedding host opcodes or expecting the model's natural language response to directly mutate repository code or proof states.

### 3.2 Packet: The Typed Machine Envelope
A **Packet** ($P \in \mathcal{P}$) is a machine-readable, content-addressed syntactic envelope governed by an explicit schema (Draft 2020-12 YAML/JSON).
- **Structure:** In Envelope v2, every packet carries frozen top-level slots:
  1. `schema_id`: Explicit schema URI (e.g., `core.symbol_game.envelope.v2`).
  2. `task_data`: Immutable task context and problem binding digests.
  3. `protected_boundary`: Declared forbidden mutation paths.
  4. `budget`: Resource ceilings (token floors, round limits, step timeouts).
  5. `candidate_payload`: Untrusted proposed mutations, diffs, or symbol terms.
  6. `witness_data`: Cryptographic signatures, parent hash chains, or proof witnesses.
- **Four-Object Lifecycle:**
  $$\text{Problem / Carrier Contract} \longrightarrow \text{Candidate Packet} \longrightarrow \text{Verifier Contract} \longrightarrow \text{Verification Receipt}$$
- **Anti-Pattern:** Self-certifying candidates. A candidate packet must never assert its own validity (`is_valid: true`, `terminal: PASS`). Only the host verification receipt carries status.

### 3.3 Stage: The Epistemic Stratum in the Presentation Tower
A **Stage** ($S_n$) is a distinct level of derivational maturity and obstruction resolution. It is not a public pipeline stage (numbered 1 to 11). Calling the $S(n)$ tower a Postnikov tower would need a declared realization functor and homotopy-truncation argument, which this page does not supply; "presentation tower" is the scoped term.
- **Decoupled Coordinates:** Every stage is defined by the pair $(s_n, H_n)$:
  - $s_n = |W_n^{\mathrm{active}}|$: count of currently surviving unresolved Genesis obstruction receipts. The normative core counts are $s = (0, 1, 1, 1, 0, 1, 1)$ for $S(0)$ to $S(6)$, so $s_0 = 0$ and $s_4 = 0$. (An earlier version of this line said $s_0 > 0$; that contradicts the normative counts.)
  - $H_n$: Cumulative persistent history certificates. The earlier figure $|H_4| = 5$ was not traced to a source in this pass.
- **The Two Boxed Laws** (as stated in the governing Genesis rule):
  1. $S(n+1)$ may contain only structure forced by an unresolved Genesis obstruction at $S(n)$.
  2. A mathematical realization $R(S(n))$ has no authority to extend $S(n)$.
- **Retraction law (a separate invariant, not one of the Two Boxed Laws):** the section lift $u_N: S(N) \to S(N+1)$ and the typed retraction $r_N: S(N+1) \to S(N) \sqcup \{\mathrm{NON\_DESCENT}\}$ satisfy $r_N(u_N(x)) = x$; terms outside the image of $u_N$ map to $\mathrm{NON\_DESCENT}$. The pair is a section/retraction, not an involution ($u_N \circ r_N \neq \mathrm{id}$). The earlier text called the retraction "unique"; the rule claims no uniqueness.
- **Anti-Pattern:** Conflating a stage with a step in a CI script. A stage is a mathematical quotient level; advancing a stage requires extinguishing an obstruction with an immutable receipt.

### 3.4 Mode: The Operational Communication Dialect
A **Mode** ($M_k, k \in \{1,\dots,20\}$) is an operational presentation profile restricting the grammar, alphabet, and interactive protocol between player and host.
- **Cluster Hierarchy:** 20 canonical modes grouped into 5 clusters. The table below is read from [mode_catalog.yaml](../../../../pfp/infrastructure/yaml/modes/mode_catalog.yaml) at the 2026-10-20 pin; clusters are not contiguous ranges. (An earlier list here gave contiguous ranges 01-04, 05-08, ... with different mode names; it did not match the catalog.)

  | Cluster | Modes |
  | --- | --- |
  | I: Carrier & Representation | 1 Hieroglyphics & Glyph Alphabets; 2 Packets & Sealed Envelopes; 6 CoT Scratchpad Boundary Probes; 15 Interactive TUI / REPL Live Board |
  | II: Internal Steering | 3 Attention Head & Logit Steering; 4 Epistemic Antibody Injections; 5 Skill Injection & Operad Morphisms |
  | III: Group & Cochain Structure | 7 S(n) Permutation & Braid Equivariance; 8 Discrete Cochain Involutions; 12 Simplicial Carrier Representation; 13 Normal Form Confluent Chase (0NF to 6NF) |
  | IV: Dialectical & Adversarial | 10 Cemetery DAG Mining; 11 Adversary Adversarial Tribunal; 14 Fail-Closed Typed Refusal; 16 4E Cognitive Autopoiesis; 17 Polygraph Confluence Consensus; 20 Multi-Agent Debate & Oversight |
  | V: Foundational Mechanization | 9 Lean 4 Proof Kernel Elaboration; 18 MUB(6) Moduli Variety; 19 Genesis First-Cut Marking |

  Counts: 4 + 3 + 4 + 6 + 3 = 20.
- **Role:** Restricts channel bandwidth and syntax; does not alter underlying carrier theorems or state invariants.

---

## 4. Adversary Red-Team Anti-Pattern Catalogue

1. **The "Hype-as-Proof" Category Error:**
   - *Defect:* A prompt template or test script claims an LLM output establishes mathematical correctness without an external oracle.
   - *Remedy:* Replace with claim hygiene discipline: output "supports in this toy model" or "demonstrates structural compliance with schema $X$."
2. **The "Leaky Candidate" Defect:**
   - *Defect:* A candidate proposal includes fields reserved for verifier receipts (e.g. `bianchi_closure: true`, `hodge_residual: 0.0`).
   - *Remedy:* Reject fail-closed. Candidates propose; only host verifiers certify.
3. **The "Global Sweeper" Defect:**
   - *Defect:* Attempting to run unbounded whole-suite test sweeps across the repository.
   - *Remedy:* Run strictly targeted, individual test files (`py -3.12 -m pytest path/to/test.py`).
4. **The "Host Path Drift" Defect:**
   - *Defect:* Hardcoding references to deprecated scratch directories (`ow/pfp_v0.2/`).
   - *Remedy:* Reconcile all discovery adapters (`mode_discovery.py`, `check_grammars.py`) to canonical estate locations (at the 2026-10-20 pin: `education/documentation/004_oepfp/` for grammar and teaching material, `pfp/infrastructure/yaml/` for runtime YAML).

---

## 5. Consolidated Taxonomy & Estate Layout (historical)

All artifacts previously dispersed under `ow/pfp_v0.2/` were consolidated under:
`education/documentation/030_the_symbol_game_proposal_fidelity_protocol_pfp/`

The tree below is that historical layout. At the 2026-10-20 pin the strand is `004_oepfp/` and holds `README.md`, `_how_to_play/`, `_images/`, `curriculum/`, `docs/`, `encyclopedia/` (95 entries), `grammar/`, `lean4/` (`CarrierOrigin.lean`, `ThymusScreening.lean`), `levels/`, `math/` and `rewriting/`. The runtime directories `stages/`, `modes/`, `prompts/`, `schemas/`, `gates/` and `fixtures/` live under `pfp/infrastructure/yaml/`; `gates/` there holds 22 numbered gate files plus `gate_register.yaml`, not 13. `04_pfp_cec/`, `packetization/`, `papers/`, `pilots/` and `python/` are not present in the strand.

```
030_the_symbol_game_proposal_fidelity_protocol_pfp/
├── 04_pfp_cec/                 # Filtration principles, surviving ideas ledger, foundations
├── math/                       # Primitive difference, Examiner theorems, obligations register
├── (moved to ../000_pre_genesis/) # Empirical genesis, trial logs, immune antibodies
├── stages/                     # Sequential controller, stage types, stage models (Stage 1-8)
├── modes/                      # 20 canonical modes, modes_manifest.yaml, mode schemas
├── prompts/                    # Golden prompts, template models, raw originals
├── rewriting/                  # Prompt rewriting models, relational profiles, ADRs
├── packetization/              # Wire grammar, SGPP v2 kernel, family specs, algorithms
│   └── packets/                # Genesis cycle balance wire & 4-object JSON test instances
├── schemas/                    # Draft 2020-12 YAML schemas for all packet families
├── gates/                      # 13 fail-closed verification gates (Syntax Prefilter Cold to Adversary)
├── fixtures/                   # Long-horizon Run F task fixtures (v1, v2)
├── grammar/                    # EBNF grammars, check_grammars.py recognizer, conformance cases
├── lean4/                      # Formal CarrierOrigin.lean constructive kernel
├── encyclopedia/entries/       # 95 authoritative symbol game and PFP domain entries
├── papers/                     # Formal papers (000_pfp_minimum_theorem, etc.)
├── pilots/                     # Pilots, including the former staged demos (demo_000, demo_003, ...)
├── python/                     # Clean architecture Python domain, use cases, and controllers
└── docs/                       # Master synthesis, architecture, review prompts, canary ledgers
```

---

## 6. Claim Hygiene Attestation

1. **What this artifact supports:**
   - Supports a strict, typed four-axis separation between Prompts, Packets, Stages, and Modes.
   - Documents the complete consolidation of all assets from `ow/pfp_v0.2/` into `030_the_symbol_game_proposal_fidelity_protocol_pfp/`.
   - Documents the update of discovery adapters intended to let the consolidated estate's tests pass. (No test run is attached to this claim; it is historical.)
2. **What this artifact does NOT support:**
   - Does not assert that generative LLM prompt outputs are mathematically correct or formally verified without external sovereign oracle receipts.
   - Does not assert global completeness of the 20 canonical modes beyond the documented cluster contracts.
3. **Narrowest defensible claim:**
   - Under the declared schemas and EBNF specifications, separating prompt generation, packet encapsulation, and stage-level obstruction tracking prevents category errors and enforces fail-closed verification.
4. **Next test needed:**
   - Execute the targeted test suite in `education/code/tests/` to verify end-to-end receipt generation across all consolidated packet schemas.
   - *Note, 2026-10-15 (`201dc8d`):* `education/code/` no longer exists. PFP tests are under `pfp/tests/`, for example `pfp/tests/protocol/`.

<!-- source: 07_sentinel_ai_integration.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Symbol Game Integration with Sentinel AI"
kind: integration-specification
audience:
  - engineers
  - coding-agents
  - product-engineers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp
  - education/documentation/004_oepfp
last_verified: 2026-10-20
verification_scope: crate, module and type names checked against tracked source; the integration itself is proposed
---

# 07. Symbol Game Integration with Sentinel AI

> **Authority Boundary:** This document defines the integration surface between `symbol_game` and `sentinel_ai`. It does not claim the Symbol Game mints Core authority. Authority belongs to the validators.

> **Current-source status (2026-10-20, pin `c419cc6beb`): proposed integration.** No `sentinel_ai` crate or package is tracked: the name appears in prose and as a path string `engine/products/sentinel_ai/web/app/page.tsx` in the CI impact selector (`operations/use_cases/cicd/impacted_crates.py` lines 157 and 250), and `engine/products/` is not present. None of the endpoints `/api/v1/query`, `/api/v1/query/stream`, `/api/v1/health` or `/api/v1/feedback` is implemented in tracked Python, Rust or TypeScript. The Rust crate is `core_symbol_game` ([Cargo.toml](../../../../engine/crates_rs/core_symbol_game/Cargo.toml)), with 88 `*.rs` files under `src/` and subdirectories `bin/`, `epics/`, `foundation/`, `host/` and `invoke/`. It has no `adapters`, `policies`, `evaluators`, `solvers`, `engines`, `health` or `lifts` modules, so the file counts in "Existing Code Alignment" below are historical. A word search of tracked code found no definition of `PacketCompiler`, `RepairPayload`, `ConfidenceLabel`, `ConsecrationState`, `ImmuneSnapshot`, `ShapeRankings` or `ModelSelector`. `OperatorRegistry` exists only in the unrelated `engines` crate. `symbol_game_math_spine.md` is not present at the path this page assumes.

## 0. Design Principle

The user submits a question. The user receives an answer with a confidence label. Between those two events, the system compiles the question into constrained packets, forces the LLM to emit parseable candidates, validates them mechanically, repairs failures silently, and decodes the result. The user never sees the packet grammar.

## 1. Component Mapping

> **Note (domain-specificity is functorial at the obstruction layer, not the packet layer).** Cross-domain packetization is a domain-indexed FAMILY of Kleisli arrows {η_D^♯ : RawInput_D → TypedPacket_D ⊎ 𝔽}, NOT a single functor. Genuine functoriality lives at the obstruction functor 𝒪^• : ℕ≤5^op → CoCh (spine §III.6); a domain is made concrete by declaring its carrier cochain complex C_D^• and admissible operator families, while the 5 effect-classes (E/I/C/R/M) stay domain-invariant. See canonical math spine §III.6.

The 9 components from the product architecture (`_audit_05`) map to concrete modules:

| #   | Component               | Crate/Module                                     | Traits/Types                                           |
| :-- | :---------------------- | :----------------------------------------------- | :----------------------------------------------------- |
| 1   | User Prompt Intake      | `sentinel_ai::intake`                            | `PromptShape`,`EvidenceCeiling`,`PacketCandidate`      |
| 2   | Packet Compiler         | `symbol_game::adapters`+`symbol_game::policies`  | `PacketCompiler`,`PacketEnvelope`,`ValidatorRoute`     |
| 3   | LLM Candidate Generator | `sentinel_ai::generators`                        | `ModelSelector`,`ModelId`, HTTP/file/claude backends   |
| 4   | Validator Pipeline      | `symbol_game::evaluators`+`symbol_game::solvers` | `LocalValidator`,`BoundaryValidator`,`Terminalizer`    |
| 5   | Repair Loop             | `symbol_game::engines`+`symbol_game::health`     | `RepairPayload`,`RepairBudget`, loop detection         |
| 6   | Response Decoder        | `sentinel_ai::decoders`                          | `ConfidenceLabel`,`EvidenceScope`,`UserResponse`       |
| 7   | Operator Memory         | `symbol_game::lifts`+`symbol_game::policies`     | `OperatorEntry`,`OperatorRegistry`,`ConsecrationState` |
| 8   | Epistemic Immune System | `symbol_game::health`                            | `Antibody`,`ImmuneSnapshot`,`HardRule`                 |
| 9   | Prompt Shape Ranking    | `sentinel_ai::ranking`                           | `GraphNode`,`GraphEdge`,`ShapeRankings`                |

### Existing Code Alignment

The `symbol_game` crate (91 Rust source files) already provides:

- **Evaluators** (22 files): audit, verdict, MSS-mu, Phi analysis, transition checking
- **Solvers** (8 files): expression verification, batch certification
- **Policies** (9 files): contracts, evidence, governance, licensing
- **Lifts** (9 files): lift licensing, cost models, stage-3 review
- **Health** (6 files): quarantine, red flags, structural issues
- **Certificates** (3 files): certificate and refusal types
- **Engines** (4 files): markdown rendering, API, reports

The `sentinel_ai`product has a Next.js web app and a`.docs/src_proposal` Rust skeleton with certificates, policies, replay, terminalizers, types, validators, and witness modules.

## 2. API Surface

### 2.1 HTTP Endpoints

```text
POST /api/v1/query
  Request:  { prompt: string, domain_hint?: string, evidence_ceiling?: string }
  Response: { answer: string, confidence: ConfidenceLabel, evidence_scope: EvidenceScope, caveats: string[] }

POST /api/v1/query/stream
  Request:  same as /query
  Response: Server-Sent Events with intermediate status updates

GET  /api/v1/health
  Response: { status: "ok"|"degraded", validators_active: number, operators_registered: number }

POST /api/v1/feedback
  Request:  { query_id: string, rating: "good"|"bad"|"wrong", details?: string }
  Response: { acknowledged: true }

```

### 2.2 Request/Response Schema

```rust
pub struct QueryRequest {
    pub prompt: String,
    pub domain_hint: Option<DomainId>,
    pub evidence_ceiling: Option<EvidenceCeiling>,
    pub session_id: Option<SessionId>,
}

pub struct QueryResponse {
    pub query_id: QueryId,
    pub answer: String,
    pub confidence: ConfidenceLabel,
    pub evidence_scope: EvidenceScope,
    pub caveats: Vec<String>,
    pub latency_ms: u64,
}

```

### 2.3 Authentication

- API key authentication via `Authorization: Bearer``<key>`` header
- Rate limiting per API key (default: 60 queries/minute)
- User tier determines evidence ceiling caps and repair budget

## 3. Packet Routing

### 3.1 PromptShape Classification

The intake component classifies the user prompt into a shape that determines which packet families are viable:

```rust
pub enum PromptShape {
    FactualLookup,        // → JsonSchema packet
    CodeRewrite,          // → CodeRewriteAst packet
    MathProof,            // → DslCertificateTrace or Sequent packet
    Optimization,         // → LpPrimalDual packet
    Classification,       // → OperatorClassification packet
    CreativeGeneration,   // → minimal validation, ShapeOnly ceiling
    DiagnosticQuery,      // → CochainObstruction packet
    MultiStep,            // → pipeline of multiple packet families
    Ambiguous,            // → prompt clarification before compilation
}

```

### 3.2 Family Selection

The Packet Compiler selects families based on:

1. **PromptShape** → candidate families (hard mapping)
2. **Prompt Shape Ranking** → historical performance per shape+family pair
3. **Operator Memory** → available operators for this domain
4. **Epistemic Immune System** → suppressed patterns to avoid

Selection produces a ranked `Vec``<PacketCandidate>`` with confidence scores.

## 4. Operator Memory Integration

### 4.1 Storage

Operators are stored in PostgreSQL (the existing `DATABASE_URL` connection):

```sql
CREATE TABLE operator_registry (
    operator_id UUID PRIMARY KEY,
    operator_class TEXT NOT NULL CHECK (operator_class IN ('E','I','C','R')),
    domain_id TEXT NOT NULL,
    admitted_at TIMESTAMPTZ NOT NULL,
    usage_count BIGINT DEFAULT 0,
    success_count BIGINT DEFAULT 0,
    failure_count BIGINT DEFAULT 0,
    reliability_score DOUBLE PRECISION DEFAULT 1.0,
    consecration_state TEXT DEFAULT 'Candidate',
    last_used TIMESTAMPTZ
);

```

### 4.2 Retrieval and Composition

When the Packet Compiler builds a packet, it queries the registry for operators matching the domain and class:

```rust
impl OperatorRegistry {
    fn get_by_domain_class(&self, domain: &DomainId, class: OperatorClass) -> Vec<OperatorEntry>;
    fn get_consecrated(&self, domain: &DomainId) -> Vec<OperatorEntry>;
    fn compose(&self, op1: &OperatorEntry, op2: &OperatorEntry) -> Option<OperatorEntry>;
}

```

Composition follows the rewrite table from `symbol_game_math_spine.md` §6.7. The composed operator is registered as a new entry if its compressed form is novel.

### 4.3 Decay

Decay runs as a batch job (hourly):

- Time decay: `reliability *= 0.99^days_inactive`
- Failure penalty: `reliability -= 1/(usage_count + 1)` per failure
- Quarantine at `reliability < 0.3`
- Consecrated operators have reliability floor of 0.5

Worked example of the proposed rule (arithmetic only; no implementation exists). Start at `reliability = 1.0`:

| Event | Computation | Reliability |
| --- | --- | --- |
| 30 days inactive | `1.0 * 0.99^30` | 0.7397 (to 4 places) |
| then one failure at `usage_count = 9` | `0.7397 - 1/(9 + 1)` | 0.6397 |
| inactivity alone, from 1.0 | smallest `d` with `0.99^d < 0.3` is `d = 120` | 0.2994, so quarantine after 120 idle days |

Two design gaps follow. First, `reliability_score DOUBLE PRECISION` and the decimal factors are binary floating point, while PFP host metrics are exact rationals ([10](10_functional_metric_ownership.md)); an implementation should state whether this score is a ranking heuristic outside the exact core. Second, "quarantine below 0.3" and "floor 0.5" together mean a consecrated operator can never reach quarantine through decay alone.

## 5. Epistemic Immune System Integration

### 5.1 Antibody Generation

Antibodies are generated automatically from validator rejections:

| Trigger                                   | Antibody Type        | Rule                                     |
| :---------------------------------------- | :------------------- | :--------------------------------------- |
| Same error code 3+ times for shape+family | Suppress             | Block this family for this shape         |
| Operator consecrated                      | Prefer               | Start with this operator for this domain |
| Operator reliability < 0.3                | Quarantine           | Isolate operator pending review          |
| User reports "wrong"                      | Suppress (candidate) | Flag for manual review                   |

### 5.2 Integration Flow

```text
Packet Compiler queries ImmuneSnapshot:
  → suppressed_patterns: skip these families/operators
  → preferred_patterns: prioritize these families/operators
  → quarantined_operators: exclude from composition
  → hard_rules: apply blocking rules before compilation

```

## 6. Prompt Shape Ranking

### 6.1 Graph Structure

The ranking graph has nodes for prompt shapes, packet families, operators, obstruction types, and terminal statuses. Edges record resolution events with weights.

```text
PromptShape --[Produces]--> ObstructionType
ObstructionType --[RepairedBy]--> RepairStrategy
RepairStrategy --[Uses]--> Operator
Operator --[ValidatedBy]--> Validator
ResponseShape --[LeadsTo]--> TerminalStatus

```

### 6.2 Routing Table

Graph centrality (inverse PageRank) is computed hourly as a batch job. The result is a cached routing table:

```rust
pub struct RoutingTable {
    pub shape_to_families: BTreeMap<PromptShape, Vec<(PacketKind, f64)>>,
    pub family_to_operators: BTreeMap<PacketKind, Vec<(OperatorId, f64)>>,
    pub computed_at: Timestamp,
}

```

Per-request queries hit the cached table, not the graph directly.

## 7. Confidence Labeling

The Response Decoder maps terminal status and authority ceiling to user-facing labels:

| TerminalStatus     | AuthorityCeiling | ConfidenceLabel |
| :----------------- | :--------------- | :-------------- |
| Certificate        | BoundaryChecked  | Verified        |
| Certificate        | LocalReplay      | Verified        |
| Certificate        | ShapeOnly        | HighConfidence  |
| Repair (succeeded) | any              | BestEffort      |
| Refusal            | any              | Refused         |
| OracleNeeded       | any              | CannotVerify    |
| Budget exhausted   | any              | LowConfidence   |

The user sees: answer text, confidence label, evidence scope (what was/was not checked), and caveats.

## 8. Latency Budget

| Component                      | Budget   | Notes                          |
| :----------------------------- | :------- | :----------------------------- |
| Prompt Intake + Classification | 500ms    | Local computation              |
| Packet Compilation             | 200ms    | Registry query + compilation   |
| LLM Generation                 | 10-15s   | Dominant cost                  |
| Validator Pipeline (8 stages)  | 2-5s     | Depends on packet family       |
| Repair Loop (per iteration)    | 5s       | LLM re-generation + validation |
| Response Decoding              | 100ms    | Stateless mapping              |
| **Total (no repair)**          | **~18s** | Within 30s budget              |
| **Total (1 repair)**           | **~23s** | Within 30s budget              |
| **Total (2 repairs)**          | **~28s** | At budget limit                |

Max repair iterations default to 2 to stay within the 30s latency ceiling.

## 9. Deployment Topology

```text
┌─────────────────────────────────────────┐
│  sentinel_ai (Next.js web app)          │
│  ├─ /api/v1/query  → API routes        │
│  ├─ /api/v1/health → health check      │
│  └─ Web UI (chat interface)             │
└──────────────┬──────────────────────────┘
               │ HTTP/gRPC
┌──────────────▼──────────────────────────┐
│  symbol_game (Rust crate, via PyO3)     │
│  ├─ Packet Compiler                     │
│  ├─ Validator Pipeline                  │
│  ├─ Repair Loop                         │
│  ├─ Operator Memory (PostgreSQL)        │
│  └─ Epistemic Immune System             │
└──────────────┬──────────────────────────┘
               │ HTTP (OpenAI-compatible)
┌──────────────▼──────────────────────────┐
│  LLM Backends                           │
│  ├─ Claude (Anthropic API)              │
│  ├─ DeepSeek (OpenAI-compatible)        │
│  ├─ Run G (Google API)                 │
│  ├─ Local models (Ollama/vLLM)          │
│  └─ File backend (deterministic tests)  │
└─────────────────────────────────────────┘
               │ SQL
┌──────────────▼──────────────────────────┐
│  PostgreSQL                             │
│  ├─ operator_registry                   │
│  ├─ antibody_map                        │
│  ├─ ranking_graph                       │
│  └─ audit_trail                         │
└─────────────────────────────────────────┘

```

### Integration Bridge

The `symbol_game`Rust crate is compiled as a PyO3 extension module (`core_core`). The sentinel_ai Next.js app calls it via:

1. **Direct Python import** from API routes (via `core_core` PyO3 module)
2. **HTTP service** if deployed as a standalone validator service

The `SYMGAME_LLM_ENDPOINT`,`SYMGAME_LLM_MODEL`, and`SYMGAME_LLM_KEY`environment variables configure the LLM backend. The file backend (`--backend file`) enables deterministic testing without LLM API calls.

<!-- source: 08_native_rust_host_architecture.md -->

---
documentation_contract: symbol-game-documentation/v1
title: Native Rust host reference
kind: public-contract-reference
audience:
- engineers
- coding-agents
status: supported-laboratory-surface
maturity: supported-laboratory
claim_status: source-grounded
authority_effect: "None"
source_paths:
- engine/crates_rs/core_symbol_game/Cargo.toml
- engine/crates_rs/core_symbol_game/src/lib.rs
- engine/crates_rs/core_symbol_game/src/main.rs
- engine/crates_rs/tests/core_symbol_game/host_contract.rs
- engine/crates_rs/core_symbol_game/src/protocol.rs
- engine/crates_rs/core_symbol_game/src/invoke.rs
source_revision: c419cc6beb
prerequisites: []
verification: py -3.12 -m pfp.scripts.docs_integrity validate
aliases: []
related:
- 09_runtime_actions_and_governor.md
- 01_digest_and_canonical_serialization.md
last_verified: 2026-10-20
verification_scope: command list and limits read from main.rs, protocol.rs and invoke.rs; no cargo build or test run
---

# 08. Native Rust Host Reference & Verification Contracts

AuthorityEffect: None.

core_symbol_game is the supported native laboratory host for one narrow,
exact candidate-evaluation path. Its output is unsigned laboratory evidence,
not an admission or promotion decision.

## Supported consequential operation

With no operation argument, the binary reads one bounded HostRequestV1 JSON
document from standard input and writes a HostOutcomeV1 JSON document to
standard output. The supported profile is evaluate_candidate with request
schema core.oesos.rust-prime-host-request.v1 and outcome schema
core.oesos.rust-prime-host-outcome.v1.

The host parses strictly, recomputes request and packet identifiers, validates
the carrier manifest, performs exact replay, checks the supplied candidate
against the replayed normal form, and returns exact summaries or typed
refusals.

## Commands

| Command | Input | Output | Scope |
| --- | --- | --- | --- |
| --mcp | MCP messages on stdin | MCP responses on stdout | Serves `core_symbol_game::mcp` (added to this table 2026-10-20) |
| --describe | none | host description JSON | Schemas, limits, registry hash, source revision, attestation |
| --describe-runtime | none | runtime description JSON | Derived adapter list only |
| --derive-carrier-manifest | CarrierDeclarationV1 JSON | carrier manifest JSON | Manifest construction |
| classify-board | board JSON | board verdict JSON | Legacy finite gauge-board classification |
| invoke | RuntimeRequestV1 JSON | RuntimeOutcomeV1 JSON | Dispatchable runtime actions |
| default | HostRequestV1 JSON | HostOutcomeV1 JSON | Supported exact candidate evaluation |

The dispatch order in [main.rs](../../../../engine/crates_rs/core_symbol_game/src/main.rs) (lines 19-127 at the 2026-10-20 pin) is: `--mcp`, `--describe`, `--describe-runtime`, then read stdin, then `--derive-carrier-manifest`, `classify-board`, `invoke`, then the default evaluation when no argument is given. Any other first argument returns the error `unsupported operation` after stdin has been read.

Use the workspace manifest:

~~~powershell
cargo run --quiet --manifest-path engine/crates_rs/Cargo.toml -p core_symbol_game -- --describe
~~~

## Resource fences

The supported request has a one-megabyte ceiling (`MAX_HOST_REQUEST_BYTES = 1_048_576`
in [protocol.rs](../../../../engine/crates_rs/core_symbol_game/src/protocol.rs)
line 19), exactly one candidate, and declared bounds for edges, vertices plus faces, dense matrix cells, Prime
writes, and timeout. Exact values use minimally encoded decimal strings and
BigRational semantics; JSON floats are refused.

The `invoke` path reads a larger prefix, `MAX_PROMPT_ARTIFACT_RUNTIME_REQUEST_BYTES = 12 * 1024 * 1024`
(12,582,912 bytes), so the large prompt-artifact actions can be identified; other runtime actions keep
the complete-envelope limit `MAX_RUNTIME_REQUEST_BYTES = 65_536` (64 KiB)
([invoke.rs](../../../../engine/crates_rs/core_symbol_game/src/invoke.rs) lines 47 and 53).
The dense-matrix cell bound is also `1_048_576` (`MAX_DENSE_MATRIX_CELLS`, protocol.rs line 22).

The declared timeout is an intake field, not an in-process wall-clock
watchdog. A deployment needing a kill boundary must enforce one outside the
process and preserve that enforcement as separate evidence.

## What a successful laboratory result means

A successful fixture can include replayed exact summaries, commitments, and
typed conformance information. It remains unsigned laboratory evidence:

- digest and commitment fields establish integrity only when their expected
  anchors are held independently;
- an outcome root does not authenticate a producer;
- partial Prime conformance remains partial;
- a local exact repair does not authorize a global admission.

Consumers must retain the reported refusal and attestation fields. Do not
relabel an unsigned local outcome as VERIFIED_EXACT or use it to promote code,
policy, or authority.

## Verification source

The host contract test is the executable construction reference:

~~~powershell
cargo test --manifest-path engine/crates_rs/Cargo.toml -p core_symbol_game --test host_contract
~~~

For packet formats and profile distinctions, continue with
[digest and canonical serialization](01_digest_and_canonical_serialization.md). The earlier target `ref_wire_master_canonicalization_and_codec_specification.md` is not present.

<!-- source: 09_runtime_actions_and_governor.md -->

---
documentation_contract: symbol-game-documentation/v1
title: Runtime action reference
kind: public-contract-reference
audience:
- engineers
- coding-agents
status: active
maturity: source-grounded-runtime
claim_status: source-grounded
authority_effect: "None"
source_paths:
- engine/crates_rs/core_symbol_game/src/invoke.rs
- engine/crates_rs/core_symbol_game_runtime/src
source_revision: 305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d
prerequisites: []
verification: py -3.12 -m pfp.scripts.docs_integrity validate
aliases: []
related:
- 08_native_rust_host_architecture.md
- 01_digest_and_canonical_serialization.md
- 11_mss_n_machine_wire_registry.md
last_verified: 2026-10-22
verification_scope: adapter and action names parsed from git show HEAD:invoke.rs at 305b9690; no cargo build or test run. The worktree copy of invoke.rs was dirty and was not the counted text.
---

# 09. Runtime Action Reference & Dispatch Governor

AuthorityEffect: None.

The native host dispatches runtime requests through the action registry in
core_symbol_game/src/invoke.rs. That registry, not a hand-maintained
capability list, is the source of truth. Query --describe-runtime when an
integration needs the currently advertised adapter names.

## Action families

| Adapter | Actions and role |
| --- | --- |
| canonical | Wire, unwire, canonical JSON/bytes, and domain digests |
| diff_parser | Strict unified-diff parsing |
| code_change | Proposal creation, candidate submission, and gate evaluation |
| research_evidence | Bounded research-source intake |
| scoring_frontier | Proposal scoring and ranking |
| f2 | Finite gauge-board classification |
| prompt_turn | Reply residual validation |
| rewriting | Critical-peak evaluation, pair enumeration, and permutation-order checks |
| rational | Exact L1 certificate verification and primal-dual solving |
| coda | CODA evaluation and verification |
| functional | Rust-owned functional evaluation and verification |
| linear_algebra | Exact determinant, rank, LDLT, positivity, minors, and characteristic polynomial |
| homology and holonomy | Exact boundary and ordered-loop checks |
| ddc, prime, lggr, pharmacy | DDC tape checks, Prime handling, LGGR checks, and pharmacy detection |

### Full registry at pin 305b9690 (2026-10-22)

Read from the `runtime_actions!` table in [invoke.rs](../../../../engine/crates_rs/core_symbol_game/src/invoke.rs) as committed at `305b9690`: 150 actions in 57 adapters, in declaration order. `--describe-runtime` returns the adapter names in this order (`advertised_adapters`, which de-duplicates the first column). The summary table above is a reading aid and is incomplete. `f2` is an adapter; its action is `classify_gauge_board`. The CLI still has a separate `classify-board` operation, described in [08](08_native_rust_host_architecture.md). `homology` and `holonomy` are two adapters.

| Adapter | Actions | Action names |
| --- | --- | --- |
| `qddc` | 7 | `qddc_hodge`, `qddc_repair_projector`, `qddc_deform`, `qddc_lindblad`, `qddc_retract`, `qddc_probe`, `qddc_density` |
| `exact_math` | 2 | `math_rational_matrix`, `math_gf2_matrix` |
| `majorana` | 6 | `majorana_braid_action`, `majorana_gf2_diagnostic`, `majorana_kitaev_wire`, `majorana_multiqubit_braid`, `majorana_noise`, `majorana_noise_generate` |
| `homology` | 4 | `homology_contraction`, `homology_perturbation`, `exact_verify_boundary_closed`, `exact_verify_simplicial_boundary_law` |
| `functional` | 5 | `functional_projection_transfer`, `functional_family_bound`, `functional_family_member`, `functional_evaluate`, `functional_verify` |
| `qm_classical` | 2 | `qm_classical_evaluate`, `qm_classical_verify` |
| `workflow` | 8 | `anti_skill_detect`, `skill_garden_cull`, `skill_garden_cull_file`, `workflow_substitute`, `workflow_validate`, `workflow_graph`, `workflow_operation_v3`, `workflow_composition_v3` |
| `adversary` | 3 | `adversary_bout`, `adversary_support`, `adversary_support_file` |
| `immune` | 7 | `immune_allostery`, `immune_clonal`, `immune_admission`, `immune_activation`, `immune_screen`, `immune_pharmacy_search`, `immune_pharmacy_search_file` |
| `prompt_civilization` | 6 | `prompt_civilization`, `prompt_rank`, `prompt_metabolism`, `prompt_metabolism_file`, `learning_signals`, `learning_signals_file` |
| `intelligence` | 2 | `intelligence_lifecycle`, `intelligence_lifecycle_file` |
| `provider` | 3 | `provider_budget`, `anthropic_messages`, `anthropic_messages_file` |
| `canonical` | 5 | `canonical_wire`, `canonical_unwire`, `canonical_json`, `canonical_bytes_hex`, `domain_digest` |
| `diff_parser` | 1 | `parse_unified_diff` |
| `code_change` | 3 | `create_code_change_proposal`, `submit_patch_candidate`, `evaluate_patch_gates` |
| `research_evidence` | 1 | `intake_research_sources` |
| `glyph_trajectory` | 2 | `glyph_trajectory_execute`, `glyph_trajectory_replay` |
| `scoring_frontier` | 4 | `score_discrete_proposal`, `score_cochain_proposal`, `rank_scored_candidates`, `rank_candidate_proposals` |
| `signed_transport` | 1 | `signed_transport` |
| `f2` | 1 | `classify_gauge_board` |
| `prompt_turn` | 1 | `validate_reply_residual` |
| `prompt_artifact` | 2 | `prompt_artifact`, `immune_fence_render` |
| `reply_control` | 1 | `reply_control` |
| `rewriting` | 3 | `evaluate_critical_peak`, `enumerate_critical_pairs`, `verify_pinned_permutation_order` |
| `rational` | 2 | `verify_l1_certificate`, `exact_solve_l1_primal_dual` |
| `operad` | 4 | `operad_validate_prompt`, `operad_graft_slot`, `operad_evaluate_ideals`, `operad_check_annihilator` |
| `cochain` | 1 | `cochain_evaluate` |
| `wdp_architecture` | 1 | `architecture_dag_verify` |
| `genesis` | 2 | `genesis_resolve`, `coupled_relational_operad_verify` |
| `coda` | 2 | `coda_evaluate`, `coda_verify` |
| `continuum` | 1 | `continuum_evaluate` |
| `wdp_kernel` | 2 | `wdp_kernel_check`, `wdp_certificate_check` |
| `wdp_packet` | 2 | `wdp_packet_evaluate`, `wdp_packet_verify` |
| `genesis_reports` | 5 | `genesis_report_evaluate`, `genesis_report_verify`, `genesis_report_describe_operation`, `genesis_report_commit`, `genesis_report_verify_commit` |
| `measurement` | 2 | `measurement_evaluate`, `measurement_verify` |
| `projection` | 2 | `projection_evaluate`, `projection_verify` |
| `graph` | 3 | `graph_evaluate`, `graph_verify`, `graph_challenge` |
| `decode_control` | 2 | `verify_decode_receipt_v2`, `verify_decode_receipt` |
| `linear_algebra` | 6 | `exact_determinant`, `exact_is_positive_definite`, `exact_ldlt`, `exact_rank`, `exact_leading_minors`, `exact_char_poly` |
| `holonomy` | 2 | `exact_ordered_loop_product`, `exact_is_ordered_closure` |
| `ddc` | 1 | `ddc_verify_tape` |
| `prime` | 5 | `prime_admit`, `prime_replay_decide`, `prime_descent`, `prime_candidate_evaluate`, `prime_stage_record` |
| `lggr` | 3 | `lggr_classify`, `lggr_k_cell_classify`, `lggr_soundness` |
| `pharmacy` | 1 | `pharmacy_detect` |
| `certifiers` | 1 | `verify_phi1_form` |
| `run_folder` | 2 | `run_folder_seal`, `run_folder_verify` |
| `turn_driver` | 2 | `turn_driver_next_prompt`, `turn_driver_step` |
| `stabilizer` | 2 | `stabilizer_solve`, `stabilizer_check` |
| `jcs` | 2 | `jcs_canonicalize`, `jcs_digest` |
| `scratch_board` | 1 | `detect_stationary_attractor` |
| `lean_verify` | 2 | `lean_scan_sources`, `lean_audit_report` |
| `task_decomposition` | 1 | `decompose_task` |
| `retraction` | 2 | `retraction_turn`, `retraction_loop` |
| `debate` | 1 | `debate_localize` |
| `dda` | 1 | `dda_surgery` |
| `transport` | 1 | `simplicial_transport` |
| `challenge` | 3 | `challenge_commit`, `challenge_freeze`, `challenge_score` |

## Invocation contract

Send a RuntimeRequestV1 JSON document through the native host:

~~~powershell
Get-Content -Raw .\runtime-request.json | cargo run --quiet --manifest-path engine/crates_rs/Cargo.toml -p core_symbol_game -- invoke
~~~

The invoke operation reads at most 12,582,912 bytes (`MAX_PROMPT_ARTIFACT_RUNTIME_REQUEST_BYTES = 12 * 1024 * 1024`) so that
large prompt-artifact actions can be identified; every other action keeps the 65,536-byte
complete-envelope limit (`MAX_RUNTIME_REQUEST_BYTES`, invoke.rs lines 47 and 53). Duplicate JSON keys
are refused before decoding. It returns a
RuntimeOutcomeV1 with action name, success state, result or error, and
authority_effect = None.

## Functional boundary

The functional adapter is the only documented route for named Phi1, Gamma2,
and Xi-related receipt work. Python callers may transport a Rust-issued
result, but cannot calculate a named functional themselves. Invalid chain
laws, floats, non-canonical rationals, and unsupported budgets are refused
before a functional result is issued.

## Versioning rule

Do not copy this table into integration code as an independent capability
registry. Query --describe-runtime and bind a request to the returned surface
when the exact deployed action set matters.

<!-- source: 10_functional_metric_ownership.md -->

---
documentation_contract: symbol-game-documentation/v1
title: Functional metric ownership
kind: reference
audience:
- engineers
- coding-agents
status: active
maturity: legacy-source
claim_status: source-legacy
authority_effect: "None"
source_paths:
- engine/crates_rs/core_symbol_game/src/functional.rs
- engine/crates_rs/core_functional/src
- pfp/domain/solvers/retraction.py
source_revision: c419cc6beb
prerequisites: []
verification: py -3.12 -m pfp.scripts.docs_integrity validate
aliases: []
related: []
last_verified: 2026-10-20
verification_scope: paths in the inventory table and named refusal codes checked against tracked source; no build or test run
---


# 10. Functional Metric Ownership & Sovereign Boundaries

Named Phi1, Gamma2, and Xi calculations belong only in
`engine/crates_rs/core_functional/src`. A proposal score, parity
fraction, residual count, model confidence, or local defect is not one of
these functionals and must not be relabeled as one. Python may transport or
display a Rust-issued result once an adapter binds it to its input and
receipt. The one adapter that does this is `ExactFunctionalPort.evaluate`,
backed by the native `functional_evaluate` action (below).

## Active Symbol Game boundary

`run-turn`, `run-bout`, `run` and the top-level `--prompt` alias return
`REFUSED: RUST_FUNCTIONAL_REQUIRED` before writing output. They need a live
provider or Xi, which no Rust action serves yet. The Python `ProblemRunnerUseCase`, four
`SymbolGameRunnerUseCase` run methods, `CochainProjector.project` and seven
bridge `real_evaluators` methods raise the same typed refusal before
calculating a named value. A caller
receives a reason and a path to the sole owner instead of a synthetic zero
or a floating estimate. Historical receipt and type readers remain
importable. The finite gauge workbench uses an explicitly named parity
match score and does not issue Phi1, Gamma2, or Xi.

The DDC triad in `domain/ddc/triad.py` now refuses named calculations through
`FunctionalBoundaryUnavailable`. Its former Python LP, face-curl, and
lexicographic-edge computations were incompatible with this boundary; its Xi
in particular was not the density-distance Xi in `core_functional`.

## The Rust action, and what it revived

`functional_evaluate` (`engine/crates_rs/core_symbol_game/src/functional.rs`)
accepts an exact complex `d0`, `d1` and a degree-one residual as canonical
rational strings. It refuses `d1 d0 != 0` (`CHAIN_LAW_VIOLATED`), any JSON float
(`FLOAT_FORBIDDEN`), non-canonical rationals and oversize input
(`BUDGET_UNKNOWN`) before evaluating. It returns Phi1 from a verified
`core_functional::Phi1Functional` certificate, Gamma2 from
`Gamma2Functional::try_compute_exact_quotient` on the same residual, and the
class from `classify_exact`, plus an `input_digest` binding the receipt to the
request. `functional_verify` re-evaluates a request and names every receipt
field it does not reproduce. The positive, invalid and UNKNOWN cases are pinned
in `engine/crates_rs/tests/core_symbol_game/invoke_contract.rs`.

Gamma2 here is `||d1 x||_1`: the FOC quotient with no second-stage repairs
(`a2 = 0`), and every receipt says so in `second_stage_repairs`.

The OEOS seam recomputes `input_digest` and refuses a mismatch as
`HOST_INPUT_BINDING_MISMATCH`. `gate11-self`, `gate11-ingest` and
`gate11-project` now take every Phi1, Gamma2 and class through
`RustExactEngineAdapter.evaluate`; Gate 11 compares the fixture's claims against
those receipts and computes none of them.

## Remaining calculators outside this boundary

These are source locations to migrate or archive before claiming the rule
holds across the entire repository:

> **Path check (2026-10-20, pin `c419cc6beb`).** The top-level `research/` tree no longer exists, and three `core_solvers` file names changed. Current homes found by file name:
>
> | Path in the table below | Current tracked home |
> | --- | --- |
> | `research/papers/001_the_symbol_game/code/symbol_game_governor.py` | [`015_pfp/001_.../code/symbol_game_governor.py`](../../../../atlas/coda_atlas/F004_papers/015_pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/code/symbol_game_governor.py) (`compute_exact_phi_1` line 435, `compute_phi_1` line 648) |
> | `research/mssn_sn_tower/demos/demo_1/run_*.py` | No live copy found. |
> | `research/mssn_sn_tower/demos/demo_2/certificate_gate.py` | Retained only inside the recreated-run evidence of `015_pfp/021_recreated_demos_and_proposal_fidelity_evidence/`; separate `certificate_gate.py` files exist in [`015_pfp/001_...`](../../../../atlas/coda_atlas/F004_papers/015_pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/code/certificate_gate.py) and `015_pfp/002_...`. |
> | `research/papers/012_mutually_unbiased_bases/code/mub_verify/l1_governor.py` | [`010_mub6/code/mub_verify/l1_governor.py`](../../../../atlas/coda_atlas/F004_papers/010_mub6/code/mub_verify/l1_governor.py); `compute_phi1` (line 287) imports `compute_graph_phi1` from `adversary.infrastructure.providers.adapters.native_functional`. |
> | `core_solvers/src/phi1_l1_boundary_solver.rs` | [`solver_lp_phi1_boundary.rs`](../../../../engine/crates_rs/core_solvers/src/solver_lp_phi1_boundary.rs), which imports `Phi1Functional` and `VerifiedExactPhi1` from `core_functional`. |
> | `core_solvers/src/exact_weighted_l1_lp.rs`, `phi1_gtoc_adapter.rs` | Not present under those names. Candidates by name: `solver_lp_phi1_quotient.rs`, `solver_graph_phi1_distance.rs`, `solver_cohomology_quotient_phi1.rs`. Not confirmed as renames. |
> | `retraction.py` `compute_obstruction_score` and `ObstructionScore` | Still present. `ObstructionScore` is now defined once, in `domain/models.py` line 204, with exact `Fraction` fields `phi_1` and `gamma_2`; `domain/bridge/symbol_game_models.py` imports it. The values are still local defect scores computed in Python under the reserved names, so the naming problem remains even though the "float" description below is out of date. |

| Source | Current computation | Scope |
| --- | --- | --- |
| `research/papers/001_the_symbol_game/code/symbol_game_governor.py` | `compute_exact_phi_1` and `compute_phi_1` solve and verify a Python weighted graph obstruction. | Frozen paper reproduction code; do not import into the new CLI. |
| `research/mssn_sn_tower/demos/demo_1/run_*.py` | Per-round scripts assign Phi1/Gamma2/Xi trace values, sometimes sentinels. | Historical demo runners; not a canonical metric backend. |
| `research/mssn_sn_tower/demos/demo_2/certificate_gate.py` and `run_demo2_r*.py` | Python Gamma2 and hardcoded or scenario-specific Phi1. | Historical demo runners; not a canonical metric backend. |
| `research/papers/012_mutually_unbiased_bases/code/mub_verify/l1_governor.py` | `compute_phi1` hands the graph to the native `core_functional` binary through `native_functional.py`. Several MUB6 Python research scripts consume these values. | MUB6 research path; the Python `symbol_game_host.py` was retired on 2026-09-25 in favour of `core_mub::core_native::symbol_game_host`. |
| `engine/crates_rs/core_solvers/src/phi1_l1_boundary_solver.rs` | `solve_phi1` returns an objective and witness, and replays them as an exact certificate through `core_functional::Phi1Functional` before returning. | Canonical Rust Phi1 boundary solver; `core_mub`'s former copy was removed on 2026-09-25. |
| `pfp/domain/solvers/retraction.py` `compute_obstruction_score`, and the `phi_1`/`gamma_2` fields of both `ObstructionScore` classes (`domain/models.py`, `domain/bridge/symbol_game_models.py`) | Float boundary-violation and holonomy distances stored under the reserved names Phi1 and Gamma2. They are local defect scores, not these functionals. | Regime search. Renaming the fields touches about 20 modules and is queued as its own change. |
| `engine/crates_rs/core_solvers/src/exact_weighted_l1_lp.rs` and `phi1_gtoc_adapter.rs` | Search for primal/dual witnesses and return candidate objective values. | Rust solver dependency; the functional crate must calculate or verify any value labeled Phi1 before publication. |

This inventory is bounded to the searched Symbol Game, MUB6, Paper 001,
and Demo 1/2 source trees. It is not a claim that every repository-local
calculator has been migrated. In particular, disabling the standalone
MUB6 and paper reproduction interfaces without a replacement would remove
existing research replay. Each path rejoins live search only through
`ExactFunctionalPort.evaluate`, one path at a time; density states (Xi) still
have no Rust action.

<!-- source: 11_mss_n_machine_wire_registry.md -->

---
documentation_contract: symbol-game-documentation/v1
title: MSS-N Wire Opcode and Constructor Registry
kind: reference
audience:
- engineers
- coding-agents
status: active
maturity: canonical
claim_status: partially-implemented
authority_effect: "None"
source_paths:
- pfp/domain/tower/parser.py
source_revision: c419cc6beb
prerequisites: []
verification: py -3.12 -m pfp.scripts.docs_integrity validate
aliases: []
related: []
last_verified: 2026-10-20
verification_scope: opcode dispatch read from pfp/domain/tower/parser.py; no test run
---


# 11. MSS-N Machine Wire Opcode and Constructor Registry

**Status:** Canonical Machine Wire Registry (Levels 0–21)  
**AuthorityEffect:** `None` (Defines wire syntax and parser admission table)  
**Alphabet:** $\Gamma_{38} = \mathtt{[a\text{-}z0\text{-}9<>]}$

> **Implementation status (2026-10-20, pin `c419cc6beb`).** The former source `the_symbol_game/reference/registry.md` is not present, and the earlier `claim_status: verified` had no cited check. The executable counterpart is `validate_packet_semantics` in [parser.py](../../../../pfp/domain/tower/parser.py) (line 650, docstring "Levels 0-8"). It dispatches semantic checks for 18 of the 42 constructors in section 2: `0`, `1`, `10`, `11`, `100`, `101`, `110`, `111`, `1010`, `1011` (arity only), `1100` (arity only), `1101`, `1110`, `1111`, `10000`, `10001`, `10010`, `11010`. Every other opcode, including `1001` `GluingRecord` and everything from `10011` upward except `11010`, parses syntactically and is not rejected; only its children are checked recursively. Read section 2 as a specification register, with the 18 listed opcodes implemented.

---

## 1. Global vs. Local Tag Architecture

To eliminate ambiguity across the 38-glyph wire format, the MSS-N specification strictly distinguishes two classes of bracketed tags:

1. **Global Packet Constructors (`op<<OPCODE>...>`):**
   - The primary identifier immediately following `op<<` is a **globally unique binary opcode** drawn from the table in §2.
   - No two global constructors may share the same opcode.
   - Global constructors determine the top-level AST node type and parser dispatch rule.

2. **Parent-Scoped Child Tags (`op<<LOCAL_TAG>...>` or `<TAG_VAL>`):**
   - When `op<<0>...>`, `op<<1>...>`, `op<<2>...>` appear nested inside an outer constructor, they are **parent-local field discriminators**, not global opcodes.
   - Their meaning is scoped entirely to the enclosing parent production rule.
   - Scalar status tokens (e.g., `<0>` for `Fail`, `<1>` for `Pass`, `<2>` for `Unknown` in Kleene logic) are field values, not opcodes.

3. **Numeric Encoding Standards:**
   - **Binary Integers:** Expressed as binary digit strings in atoms: e.g., `<0>` (0), `<1>` (1), `<10>` (2), `<11>` (3), `<100>` (4), `<101>` (5).
   - **Exact Signed Rationals ($\mathbb{Q}$):** Encoded via constructor `<10010>`:
     $$\mathtt{op<<10010><sign><num><den>>}$$
     where `sign` is `<0>` ($\ge 0$) or `<1>` ($< 0$), `num` is a binary integer, and `den` is a non-zero coprime binary integer ($\gcd(\mathrm{num}, \mathrm{den}) = 1$).
   - **Floating-point representations:** Strictly prohibited across all levels (Zero-Float Invariant).

   **Worked rational encodings** (laws from `validate_rational`, parser.py lines 524-568):

   | Value | Wire | Check |
   | --- | --- | --- |
   | $-3/4$ | `op<<10010><1><11><100>>` | sign `1`, num `11` = 3, den `100` = 4, gcd(3, 4) = 1: accepted |
   | $5/1$ | `op<<10010><0><101><1>>` | den `1`: accepted |
   | $0$ | `op<<10010><0><0><1>>` | the only accepted zero |
   | $-0$ | `op<<10010><1><0><1>>` | refused: canonical zero needs sign `0` |
   | $2/4$ | `op<<10010><0><10><100>>` | refused: gcd(2, 4) = 2 |

   Limit at the pin: `_parse_binary_int` (line 273) uses `int(word, 2)` and does not reject leading zeros, so `<011>` is read as 3. The same value therefore has more than one accepted spelling (`<11>` and `<011>`), and a byte digest of the wire is not unique per value unless a producer normalizes first.

---

## 2. Unified Global Opcode Registry (Levels 0–21)

| Binary Opcode | Dec | Level | Constructor Name | Semantic Role / Payload |
| :--- | :---: | :---: | :--- | :--- |
| `<>` | — | 0 | `Void` | Primitive difference / uncarved boundary seed |
| `<0>` | 0 | 1 | `UpLift` | Context lift admitting distinguished symbol pair |
| `<1>` | 1 | 2 | `Vertex` | 0-cell vertex identifier |
| `<10>` | 2 | 2 | `DirectedEdge` | 1-cell directed transition $(u \to v)$ |
| `<11>` | 3 | 2 | `GraphContainer` | Bounded collection of vertices and edges |
| `<100>` | 4 | 2 | `ObstructionWitness` | Binds uncertified obstruction `<>` to carrier |
| `<101>` | 5 | 3 | `AbstractSimplex` | Down-closed simplex with canonical vertex ordering |
| `<110>` | 6 | 5 | `EdgeLength` | Positive metric squared length record |
| `<111>` | 7 | 5 | `MetricSimplex` | Metric simplex with complete edge length records |
| `<1001>` | 9 | 5 | `GluingRecord` | Facet identification record between metric simplices |
| `<1010>` | 10 | 5 | `DeficitReceipt` | 2D Regge angular deficit receipt template |
| `<1011>` | 11 | 6 | `HigherCell` | 2-cell boundary relation between parallel paths |
| `<1100>` | 12 | 6 | `TypedRefusal` | Typed host error/refusal packet |
| `<1101>` | 13 | 7 | `PeriodicOrbitTable` | Outer container binding shift spec to orbits |
| `<1110>` | 14 | 7 | `OrbitRecord` | Orbit period, primitivity flag, and vertex sequence |
| `<1111>` | 15 | 8 | `AdjunctionPacket` | Adjoint functor pair $(F_n \dashv U_n)$ |
| `<10000>` | 16 | 8 | `HarmonicPacket` | Canonical $\ell^1$ cochain representative $\Pi_1([c])$ |
| `<10001>` | 17 | 8 | `DualCertReceipt` | Exact primal-dual zero-duality-gap receipt |
| `<10010>` | 18 | 8 | `RationalValue` | Exact signed rational number $\pm n / d$ |
| `<10011>` | 19 | 8 | `EdgeFlow` | Dual circulation edge flow assignment $y_e^*$ |
| `<10100>` | 20 | 9 | `DaggerPacket` | Dagger profunctor involution and reversal mapping |
| `<10101>` | 21 | 10 | `QuarantinePacket` | Quarantined spectral arithmetic shadow and boundary fences |
| `<10110>` | 22 | 11 | `PolygraphPacket` | Rewrite step sequence and divergent peak join verification |
| `<10111>` | 23 | 12 | `DDAEventPacket` | Proof-relevant 13-tuple DDA event record |
| `<11000>` | 24 | 12 | `KernelPacket` | Four-field irredundant runtime kernel $(B, C, x, \Omega)$ |
| `<11001>` | 25 | 13 | `AlternationPacket` | Bounded quantifier alternation and cycle detection |
| `<11010>` | 26 | 7 | `ShiftSpec` | De Bruijn shift parameters (alphabet size, block length) |
| `<11110>` | 30 | 8 | `UnitMap` | Adjunction unit natural transformation $\eta_n$ |
| `<11111>` | 31 | 8 | `CounitMap` | Adjunction counit natural transformation $\epsilon_n$ |
| `<100100>` | 36 | 13 | `ObserverEvalPacket` | $(C, p, \sim, W, \delta, \tau)$ observer evaluation packet |
| `<100101>` | 37 | 13 | `BQNFViewPacket` | BQNF incremental view maintenance and terminal route dispatch |
| `<100110>` | 38 | 14 | `BoundedAlternationPacket` | Bounded quantifier evaluation block and AST bound limits |
| `<100111>` | 39 | 15 | `MasterHorizonPacket` | R-B-G master horizon state and authority token |
| `<101000>` | 40 | 16 | `IndObjectPacket` | Filtered ind-object diagram stage and transition morphism |
| `<101001>` | 41 | 17 | `DialectContainer` | Dialect encapsulation container (`SymBin`, `SymLft`, etc.) |
| `<101010>` | 42 | 18 | `HodgePacket` | Discrete $\ell^2$ Hodge decomposition ($c = d_0 p + h + d_1^* q$) |
| `<101011>` | 43 | 19 | `ZetaShadowPacket` | Discrete transfer / Ihara spectral shadow and pole polynomial |
| `<101100>` | 44 | 20 | `ExpansionCyclePacket` | Replayable expansion cycle detection (`EXPANSION_CYCLE_DETECTED`) |
| `<101101>` | 45 | 21 | `Regge4DPacket` | Discrete 4D Regge simplicial metric and 2-face hinge curvature |
| `<101110>` | 46 | 5 | `AlgebraicScalar` | Minimal polynomial digest, isolating interval, and coordinate components |
| `<101111>` | 47 | 5 | `IntervalScalar` | Certified isolating interval enclosure bounds and verifier digest |
| `<110000>` | 48 | 2 | `DigestRef` | Content-addressed algorithm atom and hex digest atom |

---

## 3. Disambiguation Rules

1. **Collision Avoidance:**
   - Previous drafts assigned `<10001>` to both `DualCertReceipt` (Level 8) and `dagger_packet` (Level 9). Level 9 is now globally fixed to `<10100>`.
   - Previous drafts assigned `<10011>` to both `EdgeFlow` (Level 8) and `quarantine_packet` (Level 10). Level 10 is now globally fixed to `<10101>`.
   - Previous drafts assigned `<11010>` to both `ShiftSpec` (Level 7) and `bqnf_packet` (Level 13). `BQNFViewPacket` is globally fixed to `<100101>`.
   - Draft PKT-10 reused `<1100>` for `DigestRef`. Opcode `<1100>` is reserved exclusively for `TypedRefusal` (Level 6); structured `DigestRef` is globally assigned to `<110000>`.
   - Draft PKT-20 reused `<1001>` (Level 5 `GluingRecord`) for `AlgebraicScalar` and `<1011>` (Level 6 `HigherCell`) for `IntervalScalar`. `AlgebraicScalar` is globally assigned to `<101110>` and `IntervalScalar` to `<101111>`. Exact rational numbers on the wire use `<10010>` (`RationalValue`, Level 8).
   - Draft supplement collisions between `ObserverEvalPacket` and `BQNFViewPacket` at `<100101>` are resolved by assigning `ObserverEvalPacket` to `<100100>` and preserving `BQNFViewPacket` at `<100101>`.
2. **Version Pinning:**
   - Packets omitting an explicit version token are parsed under wire protocol specification `v1.0`.
   - Structural modifications to packet layouts require incrementing the version prefix and obtaining host compiler certification.

<!-- source: 12_pr_review_and_verification_loop.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "PR Review Formal Verification Loop & Adversarial Prompts"
kind: verification-spec
audience:
  - engineers
  - coding-agents
  - reviewers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp
  - pfp/entrypoints/cli/swarm_developer.py
  - education/documentation/004_oepfp
last_verified: 2026-10-20
verification_scope: named types, skills and file paths checked against tracked source; the loop itself was not run
---

# 12. PR Review Formal Verification Loop & Adversarial Review Prompts

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/docs/` (historically `ow/pfp_v0.2/04_pfp_cec/`, no longer present)  
**Parent Document:** [`README.md`](README.md)  
**Status:** Verification Loop Specification v3.0  

> **Current-source status (2026-10-20, pin `c419cc6beb`).** This page specifies a review loop; no single executable runs all five stages. What exists at the pin:
>
> | Element | Status |
> | --- | --- |
> | `SwarmEvidenceEnvelopeV1` | Written as `evidence_envelope.json` by the composite developer CLI [swarm_developer.py](../../../../pfp/entrypoints/cli/swarm_developer.py) (lines 484-560). There is no Python or Rust class of that name. |
> | Stage 3, antibodies AB-01 to AB-07 | Not implemented. No code defines them; the pre-genesis strand calls these names labels, not admitted antibodies (see [00](00_master_synthesis_and_cartography.md)). |
> | Stage 5, Red Team Red Team | A skill, `core-red-team`, exists in the host skill roots; `AuditFindingV1` appears only in skill-operad JSON catalogs, not as a code type. |
> | Session prompts in section 4 | They name `packetization/*.md`, `symbol_game_math_spine.md` and `ow/pfp/3_code/`, none of which is present. Before using a session prompt, substitute current files, for example [04](04_symbol_game_architecture.md), [11](11_mss_n_machine_wire_registry.md) and the PFP application `pfp/`. |

---

## 1. Automated Adversary & PR Verification Architecture

To enforce absolute integrity over autonomous code contributions, every Pull Request (PR) must pass through the **PR Review Formal Verification Loop (v3)**:

```mermaid
graph TD
    PR["Candidate Pull Request / Code Change Proposal"] --> Gate1["1. Syntax & Hygiene Gate<br/>(Ruff, pure UTF-8 no BOM, lowercase filenames)"]
    Gate1 --> Gate2["2. Protected Path Firewall<br/>(Assert zero mutation of protected crates)"]
    Gate2 --> Gate3["3. Immune Antibody Array<br/>(Evaluate AB-01 through AB-07)"]
    Gate3 --> Gate4["4. Targeted Test Replay<br/>(Local CI execution, zero whole-suite sweeps)"]
    Gate4 --> Gate5["5. Adversarial Red-Team Audit<br/>(Red Team Red Team counterexample hunt)"]
    
    Gate5 -- Blockers Found --> Reject["Reject / Request Repair (&le; 3 rounds)"]
    Gate5 -- Clean Receipt --> Pass["Emit SwarmEvidenceEnvelopeV1<br/>(Awaiting human merge signal)"]
```

---

## 2. The Five Verification Stages

### Stage 1: Syntax & Mechanical Hygiene
* **BOM Cleanliness:** Source files, markdown, and JSON must be UTF-8 without Byte Order Mark (`\xef\xbb\xbf`).
* **Lowercase Filename Invariant:** All files must use strictly lowercase alphanumeric names, dashes, and underscores (`[a-z0-9_.-]+`). The only allowed uppercase filename is `README.md`.
* **Zero Linter Warnings:** Zero tolerance for unused imports (`F401`), unused variables (`F841`), or import sorting violations (`I001`).

### Stage 2: Protected Path & Sovereign Boundary Firewall
* Asserts that candidate diffs do not touch protected paths (`governance/`, core Rust solver crates, planning manifests).
* Asserts inward clean architecture dependency: `domain/` must have zero imports from `use_cases/`, `infrastructure/`, or `frontend/`.

### Stage 3: Immune Antibody Gate Array
* Evaluates the diff against all 7 learned antibodies (AB-01 through AB-07). (Proposed: no implementation exists at the 2026-10-20 pin.)
* Verifies that no silent test skips (`@pytest.mark.skip`) or unverified mock passes were introduced.

### Stage 4: Targeted Local Test Replay
* Executes only targeted test files scoped to the active change (e.g. `py -3.12 -m pytest <specific_test>.py`).
* Strictly enforces the **No Whole-Suite Sweeps** directive.
* Enforces the **Zero GitHub Actions** directive: all verification executes locally.

### Stage 5: Adversarial Red-Team Audit (Red Team Red Team)
* An independent, read-only adversarial agent inspects the diff looking for:
  1. Boundary condition violations;
  2. Hidden ungrounded assumptions;
  3. Overclaiming in docstrings or summaries.
* Emits a typed `AuditFindingV1`. If blocking findings exist, routes back for bounded repair.

---

## 3. Pull Request Submission Checklist

Before requesting human review or merge signal, the proposing agent must assert:
* [ ] Task contract digest matches parent envelope.
* [ ] All modified files are strictly lowercase (except `README.md`).
* [ ] Pure UTF-8 without BOM confirmed on all edited lines.
* [ ] Scoped unit tests run and passed locally using `py -3.12`.
* [ ] Claim hygiene checked: zero forbidden hype verbs under Claim Hygiene Rule.
* [ ] `SwarmEvidenceEnvelopeV1` generated with `AuthorityEffect: None`.
* [ ] Branch pushed to dedicated feature branch; `origin/main` untouched.

---

## 4. Interactive Review Session Prompts (Claude Code & Swarm Audits)

The following structured prompts are executed during deep verification passes and automated swarm audits. Each session builds upon the findings of the preceding one.


Drop CLAUDE.md into your project root. Then run these prompts inside Claude Code in order. Each builds on what Claude learned from the previous one.

## Session 1: Operator Algebra Deep Review

```text
Read these files in order:
1. 04_symbol_game_architecture.md
2. packetization/operator_classification_packet_v001.md
3. symbol_game_math_spine.md (specifically Part II: Operator Growth and Classification)

These define the E/I/C/R/M operator algebra for the Symbol Game. The claim is that every 
obstruction from the packetization pipeline maps to exactly one class, 
composition compresses to length <= 4, and the algebra tracks state via the 
S(n) context sequence.

Verify:
1. Does the classification priority rule (M -> R -> C -> E -> I -> M_fallback) actually partition 
   all possible declared actions? Find a counterexample or evaluate exhaustion.
2. Is the composition table (§4.5 of symbol_game_math_spine.md) sound? Check each 
   rewrite rule against the mathematical definitions (E: expansion, I: internal permutation, 
   C: boundary contraction, R: redundancy elimination, M: stationary refusal), not just the stated claims.
3. How do operator classification packets (packetization/operator_classification_packet_v001.md) mechanically 
   enforce the five effect-classes on finite token payloads without relying on LLM self-certification?
4. The S(n) context hierarchy forces lifts when context embeddings produce witnesses 
   no existing operator can resolve (e.g. S(0) -> S(1) -> S(2)). Is this well-founded? Can it loop?
5. Which results are PROVED vs CONDITIONAL? Are the conditions stated 
   precisely enough to be checkable by the verifier?

```

## Session 2: Packetization Pipeline & Verification

```text
Read these files:
1. packetization/packetization_algorithms.md
2. packetization/packetization_runtime_architecture.md
3. packetization/packetization_symbol_payloads.md

These define the Symbol Game packet system. The pipeline is:
prose -> envelope -> symbol payload -> LLM -> response -> parser -> validator -> terminalizer

Verify:
1. Trace the full chain for one concrete packet family (LP primal-dual). 
   At every stage, what data exists? What can go wrong? How is each 
   failure detected?
2. Where in this pipeline does obstruction detection happen? Where does 
   operator classification happen? Is the connection to the operator 
   algebra explicit or implicit?
3. The hostile test families (runtime_architecture §4) -- do they cover 
   all failure modes declared in the packet algorithms? Find gaps.
4. The authority ceiling mechanism -- does it correctly bound what each 
   terminal status can claim? Can a Certificate be emitted for something 
   that should be OracleNeeded?
5. Design the trait surface that connects packetization output to the 
   operator algebra input. What crosses this boundary?

```

## Session 3: Symbol Game Sovereign Rust Implementation

```text
Now read all Rust source files in the Symbol Game crates:
- engine/crates_rs/core_symbol_game/src/
- engine/crates_rs/core_symbol_game_runtime/src/
- ow/pfp/3_code/  (historical path; not present at the 2026-10-20 pin)

Map every Rust trait and struct to its corresponding mathematical object 
in the Symbol Game specification:

1. Does the Rust type structure faithfully encode the packet grammar, 
   operator algebra, and S(n) state tracking?
2. Are compile-time invariants (trait bounds, type-state) actually 
   enforcing the mathematical invariants, or are they runtime checks 
   pretending to be static?
3. Where is the Rust weaker than the math? Where does the math promise 
   something the Rust cannot enforce?
4. Where is the Rust stronger -- enforcing something the math doesn't 
   require?

Output a trait-to-math mapping table and a gap analysis for the Symbol Game.

```

## Session 4: Proposal Generator Boundary & Authority Ceilings

```text
Review the Symbol Game as a Proposal Generator Boundary (Proposal Fidelity Protocol):

1. The Symbol Game operates under AuthorityEffect: None (ae0). 
   Verify that untrusted generation cannot mint authority, advance evidence 
   ceilings, or self-certify correctness.
2. Verify the Refusal Monad (ref<1..6>): are syntax violations, authority 
   overclaims, physics overclaims, continuum imports, illegal quotients, 
   and unsupported uniqueness claims strictly trapped and halted?
3. Evaluate Local vs Global Verification: verify that local step validity 
   (LocalGreen) does not automatically imply global boundary validity 
   (GlobalGreen). Ensure false-green traps produce Refusal receipts.
4. Examine the stationary refusal law: verify that typed refusal M preserves 
   state identically (before_state = after_state) and that no automated 
   agent is permitted to perform unauthorized carrier surgery.
```

## Session 5: Final Symbol Game Consolidation

```text
You have now reviewed:
- The operator algebra and S(n) context tracking (Session 1)
- The packetization pipeline and validation gates (Session 2)
- The Rust implementation of the Symbol Game (Session 3)
- The proposal generator boundary and refusal monads (Session 4)
- The public API surface and execution pipeline (Session 5)

Produce a single document: SYMBOL_GAME_CONSOLIDATION_REPORT.md

Structure:
1. Architecture status: what's built, what's missing, what's broken
2. Mathematical status: proved, conditional, conjectural claims
3. Pipeline & Runtime status: packet envelopes, parsers, validators, terminalizers
4. API plan: MVP endpoints, first packet families, certificate format
5. Risk register: what can go wrong, ordered by impact x likelihood
6. Key milestones: immediate required fixes vs deferred research items
7. The one sentence that captures the whole system: "The Symbol Game turns unconstrained natural-language generation into typed obstruction flows, classifies every admissible resolution into E/I/C/R, halts on stationary refusal M, and certifies valid traces without conferring unearned authority."

The report must be actionable. Every finding must have a concrete next step.

```

<!-- source: 13_review_findings_and_pilot_runbook.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Review Findings & Staged Demos Runbook"
kind: runbook
audience:
  - engineers
  - coding-agents
  - testers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp
  - pfp/entrypoints/cli/pfp.py
  - workflows/library/pilot_estate/matrix/seeds.yaml
last_verified: 2026-10-20
verification_scope: command and catalog paths checked against source; the findings in section 1 were not re-audited
---

# 13. Review Findings & Staged Demos Runbook

Current execution (2026-10-12): [practical PFP and discovery](../_how_to_play/13_practical_pfp_and_discovery.md). Use the consolidated `pfp` commands there; historical profiles below do not imply current runtime support. The fixed pilot grid is retired; each new run should answer a concrete use or discovery question.


**AuthorityEffect:** `None`  
**Classification:** Audit Findings, Implementation Status & Demo Execution Runbook.  
**Status:** Canonical Reference.

---

## 1. Key Audit Findings & Remediations

1. **Primal-Dual Exactness:** Both reference solvers enumerate independent active residual equations over exact rationals, verifying circulation constraints, infinity bounds, and exact zero duality gap.
2. **Parsing Authority Firewall:** Parsing a wire never mints mathematical authority; invalid or unverified wires yield explicit `UNVERIFIED` receipts.
3. **Exact Arithmetic Integrity:** Integer constructors and rational intermediates reject float/boolean coercion and verify checked signed-64-bit bounds.
4. **LGGR Non-Binary Evaluation:** Non-binary inputs and missing flags trigger typed `POLICY_VIOLATION` or `MAP_UNDEFINED` refusals rather than unhandled panics.

---

## 2. 50-Demo Execution Runbook

To execute all 50 target demonstrations locally:

```bash
# Historical entrypoint (2026-10-08); the file is not present at the 2026-10-20 pin
py -3.12 ow/pfp_v0.2/python/controllers/run_fifty_demos.py
```

**Current-source status (2026-10-20, pin `c419cc6beb`).** `run_fifty_demos.py` and the whole `ow/` tree are gone. The current command surface is the PFP CLI ([pfp.py](../../../pfp/entrypoints/cli/pfp.py)):

| Subcommand | Purpose (from its `help` text) |
| --- | --- |
| `run-demo <demo_id>` | Execute a PFP demo by ID (examples in the help: `demo_000`, `demo_003`, `demo_004`, `demo_sn_000`) |
| `verify-contracts` | Refuses without candidate-bound checking |
| `evaluate-gates` | Evaluate Adversary Tribunal gates |
| `assemble` | Assemble a prompt packet |
| `run-pilot-suite` | Multi-test pilot suite, with `--max-cases` (default 5), `--max-provider-calls` (default 5) and `--max-output-tokens` (default 512) |
| `run-seed <seed_id>` | Numbered stages; `--stages` 1 to 11, default 5 |
| `check-seed`, `prepare-task`, `check-task` | Offline candidate and task-turn checks |

The seed catalog read by `_seed_catalog_from_snapshot` ([pilot_runner.py](../../../pfp/infrastructure/pilot_runner.py) lines 60-104) is [seeds.yaml](../../../workflows/library/pilot_estate/matrix/seeds.yaml): `total_seeds: 74`, made of 24 review seeds and 50 MSSN50 seeds. The loader refuses a count, folder-index or SHA-256 mismatch. So the "50 demos" of this runbook correspond to the 50 MSSN50 seeds inside a 74-seed catalog. Run one seed at a time; do not run the whole catalog in one command on a low-memory machine. The practical guide linked at the top gives worked commands.

<!-- source: 14_release_checklist.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Repository Release Discipline & Publication Checklist"
kind: operational-contract
audience:
  - maintainers
  - release-engineers
  - coding-agents
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - education/documentation/004_oepfp/docs/14_release_checklist.md
source_revision: c419cc6beb
prerequisites: []
verification: none at the 2026-10-20 pin (the former test education/the_symbol_game/tests/test_documentation_route_canonical.py is not present)
aliases:
  - 03_oss_packaging.md
related:
  - README.md
last_verified: 2026-10-20
verification_scope: named scripts and files checked for existence only
---

# 14. Repository Release Discipline & Publication Checklist

**Document Class:** Operational Release Governance  
**AuthorityEffect:** None. Definitive pre-release gates, secret scrubbing rules, and receipt-claim bindings.

---

## 1. Pre-Release Hard Gates

No package, paper deposit, or open-source release may proceed without satisfying all six hard gates:

1. **Clean Local Build & Test Gate:**
   - The entire package builds locally without warnings or unhandled exceptions.
   - All targeted unit, regression, and property tests pass in fresh runtime environments (`COMPUTED`).
   - Zero whole-suite unconstrained test sweeps; test execution is targeted and verified.

2. **Strict Credential & Secret Scrubbing:**
   - Scan all source files, documentation, commit messages, and sample configs for API keys, tokens, bearer secrets, and local paths.
   - Assert that no `.env` or credential files are tracked in the Git index.

3. **Explicit Dual-Licensing Declarations:**
   - The repository declares explicit licenses: code components licensed under standard open-source terms (e.g. Apache-2.0); monographs, curriculum, and documentation licensed under explicit content licenses (e.g. CC-BY-4.0).
   - Ensure `LICENSE` and `NOTICE` files are present at the root and unambiguously delineate code versus prose terms.

4. **Receipt-Bound README Claims:**
   - Every headline claim, benchmark score, or capability assertion in the `README` must link directly to an immutable, reproducible evidence receipt (`SHA-256` content-addressed).
   - Numerical claims without receipt backing are strictly forbidden.

5. **Front-Loaded Honest Limitations:**
   - Ship bounded domains, finite carriers, and conjecture statuses directly in the primary `README` or documentation introduction.
   - Do not bury failure modes, unproved transfer bridges, or carrier restrictions in fine print.

6. **Ten-Minute Quickstart Verification:**
   - A newly onboarded user or agent must be able to install and execute a minimal example in under 10 minutes.
   - The quickstart must demonstrate both a **valid acceptance receipt** and an immediate **typed refusal** on a contradictory input.

---

## 2. Release Receipt Envelope Verification

Prior to tagging or publishing a release:
- Verify that working-tree bytes match the committed release manifest (`verify_release.py --check`). No tracked file named `verify_release.py` exists at the 2026-10-20 pin; use the release tool of the package being released and record its exact command.
- Verify that `SHA256SUMS` and `MANIFEST.sha256` match all tracked files bit-for-bit.
- Assert that no source files contain UTF-8 Byte Order Marks (BOM).

<!-- source: 15_comparative_tooling_and_external_repositories.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Comparative Tooling & External Repository Evaluation"
kind: reference
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp
  - education/documentation/004_oepfp
last_verified: 2026-10-20
verification_scope: repository count and local pilot paths checked; external repositories were not re-inspected and no commits are pinned
---

# 15. Comparative Tooling & External Repository Evaluation

**Status:** Canonical Reference Manual  
**AuthorityEffect:** `None`  
**Governing Standard:** Examiner Theoretical Minimum & Claim Hygiene Rule  

---

## 1. Executive Summary & Four-Axis Architectural Demarcation

External tooling cannot cross layer boundaries or self-certify correctness. In the **Proposal Fidelity Protocol (PFP)**, all execution is structured along four strictly decoupled axes:

$$\boxed{\text{Proposal (Untrusted)} \longrightarrow \text{Evaluation (Deterministic Gate/Solver)} \longrightarrow \text{Witness (Cryptographic Receipt)} \longrightarrow \text{Authorization (Human/Policy Gate)}}$$

External repositories and community frameworks often combine proposal generation with unverified consensus, claim automated hallucination prevention, or mistake syntactic validation for semantic proof. Under PFP invariants:
1. **Generative models propose; they do not certify.**
2. **Multi-agent voting is a hypothesis topology, not an evaluation oracle.**
3. **Format compliance (valid JSON / EBNF) does not entail mathematical validity.**
4. **Gates must live in sovereign, tested code, never in prompt prose.**

Below is an evaluation of external GitHub repositories identified as potentially relevant to PFP, analyzing their concrete mechanisms, PFP axis mappings, and failure modes.

> **Inventory correction (2026-10-20).** Earlier text said 13 repositories. The tables below name 18 projects: Mathlib4, LeanDojo-v2, LeanCopilot (section 2); CivAgent, CatDock, CEO, AgentCiv (section 3); sharpen, AutoPrompt, gpt-prompt-engineer, TheBigPromptLibrary, DAIR Prompt-Engineering-Guide (section 4); vLLM, SGLang, LLMLingua, Representation Engineering, llm-attacks, Prompt Guard via llama-cookbook (section 5). Counts per section: 3 + 4 + 5 + 6 = 18. None is pinned to a commit, and this page records reading of public descriptions, not inspected behavior; the [deep research prompt review](pfp_pciv_eis_llms_deep_research_prompt.md#pass-one-review-and-second-pass-research-prompt) asks for pinned versions before any integration.
>
> **Local paths (2026-10-20, pin `c419cc6beb`).** The `pilots/` tree named below has moved. `c041_lean4_finite_lemma_proofs` is now under [`pfp/tests/demo_004/e_formal_math/`](../../../../workflows/tasks/certified_challenges/c041_lean4_finite_lemma_proofs.md). Directories `pilot_0000045` and `pilot_0000046` exist under `adversary/tests/pilots/`, but their current READMEs describe other experiments (intrinsic triangle fans and an offline Hodge slice), not "unknown filtration inputs" or "prompt compression information loss"; the pilot bindings below are historical proposals. `_intelligence/` is not present; intelligence records now live under `_ic/` (for example `_ic/antibodies/antibodies_log.md`). `operations/use_cases/adversary_bout/` is not present.

---

## 2. Formal Proof Tooling: Mathlib4, LeanDojo, and LeanCopilot

Formal theorem proving provides the mathematical backbone for PFP's obstruction evaluation.

| Repository | PFP Axis | Mechanism | Concrete Utility in PFP | Failure Mode / Boundary Fence |
|---|---|---|---|---|
| **[Mathlib4](https://github.com/leanprover-community/mathlib4)** | **Evaluation Substrate** | Homological algebra, chain complexes, simplicial sets, Dold–Kan correspondence. | Standardizes PFP definitions. Instead of writing standalone custom definitions for discrete cochains, coboundary operators $d$, and chain complexes, binds them directly to Mathlib's `AlgebraicTopology` and `CategoryTheory`. | PFP operates in discrete, finite settings with explicit rational coefficients ($\mathbb{Q}$); Mathlib abstractions can introduce non-constructive axioms or classical logic (`Classical.choice`) unless audited via `lean4-axiom-audit`. |
| **[LeanDojo-v2](https://github.com/lean-dojo/LeanDojo-v2)** | **Evaluation Harness** | Programmatic environment extracting Lean ASTs, proof states, and tactic trees. | Plugs into the PFP automated research loop (`WF_RESEARCH_PFP`). Replaces fragile CLI parsing of `lake build` stderr with structured tactic-state transition graphs. | Heavy dependency footprint; must run hermetically without requiring external network calls during local CI runs. |
| **[LeanCopilot](https://github.com/lean-dojo/LeanCopilot)** | **Proposer Only** | LLM-assisted tactic suggestion and premise retrieval. | Acts strictly as an automated **Proposer**. It suggests candidate proof tactics; the sovereign Lean 4 kernel evaluates them. | Must carry zero authority. A proposed tactic is an untrusted string until accepted by the proof kernel. |

### Concrete Pilot Binding
In `pilots/demo_004/e_formal_math/c041_lean4_finite_lemma_proofs/` (now [`workflows/tasks/certified_challenges/c041_lean4_finite_lemma_proofs/`](../../../../workflows/tasks/certified_challenges/c041_lean4_finite_lemma_proofs.md)), connect a minimal obstruction lemma (discrete boundary vanishing on a toy 3-simplex) to Mathlib's chain complex typeclass.

---

## 3. Multi-Agent Governance & Org Simulators: CivAgent, CatDock, CEO Agent

Multi-agent coordination frameworks frequently simulate management hierarchies, committee votes, or role-playing personas. PFP rejects governance by role-play prompt: social consensus does not constitute mathematical evidence.

| Repository | PFP Axis | Mechanism | Concrete Utility in PFP | Failure Mode / Boundary Fence |
|---|---|---|---|---|
| **[CivAgent](https://github.com/LeoLin990405/civagent)** | **Bout Topology** | Configurable decision topologies (centralized, distributed, veto-bearing, jury-based). | Serves as an empirical test harness for the **Adversary Adversarial Tribunal**. PFP can run identical proposals through different bout structures (direct evaluator vs. adversarial pair vs. 3-agent veto jury) to measure consensus distortion and refusal rates. | Social structures are hypotheses, not evaluators. A unanimous multi-agent consensus is not evidence of mathematical validity. |
| **[CatDock](https://github.com/CatDock/CatDock)** & **[CEO](https://github.com/ivfarias/ceo)** | **Memory Layout** | Hierarchical dispatch and durable cross-session team storage. | Inspect their disk-backed context stores to compare with PFP's `_intelligence/documentation/sessions/` and RFC 8785 canonical JSON envelopes. | Prompt-driven hierarchies tend to accumulate circular mutual agreements without fail-closed terminal states. |
| **[AgentCiv](https://github.com/agentciv/agentciv)** | **Coordination Experiment** | Simulated society where roles and governance emerge under resource constraints. | Useful for testing coordination under explicit token and communication bounds; distant from formal proof and receipt verification. | Self-reported project outcomes require independent replication before adoption. |

### Concrete Pilot Binding
In `operations/use_cases/adversary_bout/`, implement a discrete CivAgent-style veto topology as a deterministic tournament configuration, testing whether a single adversarial prosecutor stops invalid proposals faster than a voting committee.

---

## 4. Prompt Optimization, Boundary Cases & Adversarial Search

Prompt engineering and automated optimization can improve task-specific alignment, but they operate as candidate proposal shapers, not verification oracles.

| Repository | PFP Axis | Mechanism | Concrete Utility in PFP | Failure Mode / Boundary Fence |
|---|---|---|---|---|
| **[sharpen](https://github.com/sazzadurrahmaan/sharpen)** | **Intake Sanitizer (Prime -1)** | Strips speculative assumptions, demotes user claims to testable hypotheses, requires acceptance criteria. | Direct conceptual counterpart to PFP's **Algorithm Prime -1 / Prime 000** sequence. Can serve as an intake linter that refuses vague research directives and forces explicit falsification conditions before execution. | It is a text prompt pattern, not an executable gate; its output must still be validated by schema parsers. |
| **[AutoPrompt](https://github.com/Eladlev/AutoPrompt)** | **Antibody Generator** | Iterative generation of difficult boundary cases against an intent spec. | Feeds the **PFP Antibody Library** and **Cemetery DAG**. Generates adversarial boundary cases (malformed payloads, subtle sign flips, zero-norm vectors) to test whether PFP checkers fail closed. | Evaluation drift: if the generator and judge share the same model family, they can form an ungrounded consensus loop. A separate held-out deterministic oracle is mandatory. |
| **[gpt-prompt-engineer](https://github.com/mshumer/gpt-prompt-engineer)** | **Heuristic Ranking** | ELO rating via blind pairwise LLM comparisons. | Provides heuristic ranking across model prompts for educational or explanatory prose (rewriting PFP lesson docstrings for pedagogical clarity). | ELO scores measure subjective preference, not semantic correctness or mathematical truth. Unusable as a gate. |
| **[TheBigPromptLibrary](https://github.com/0xeb/TheBigPromptLibrary)** & **[DAIR Guide](https://github.com/dair-ai/Prompt-Engineering-Guide)** | **Reference Catalog** | Curated collection of system prompts, custom instructions, and reference guides. | Reference material for discovering candidate adversarial jailbreaks and boundary patterns. | Archive entries may be stale or model-specific; unvalidated as reliable defense mechanisms. |

### Concrete Pilot Binding
Use AutoPrompt's boundary-search loop to construct 20 candidate edge cases targeting `Pilot 000045` (unknown filtration inputs; historical binding, see the path note above), adding the resulting failure receipts into `_intelligence/antibodies/`.

---

## 5. Inference Constraints, Token Pruning & Security Fences

Inference-time constraints operate at the transport and tokenization layers. They enforce grammatical syntax or reduce communication latency, but cannot verify semantic truth.

| Repository | PFP Axis | Mechanism | Concrete Utility in PFP | Failure Mode / Boundary Fence |
|---|---|---|---|---|
| **[vLLM](https://github.com/vllm-project/vllm)** / **[SGLang](https://github.com/sgl-project/sglang)** | **Transport / Syntax Gate** | Guided decoding (Outlines/Regex/EBNF) and high-throughput serving. | Enforces strict syntax at emission time for local model pilots (Symbol Game turn packets matching the EBNF grammar in [`grammar/`](../grammar/)). | Syntactic validity $\neq$ semantic validity. A well-formed RFC 8785 packet containing a false cochain certificate is still mathematically invalid. |
| **[LLMLingua](https://github.com/microsoft/LLMLingua)** | **Lossy Transport Probe** | Budgeted token pruning via small language model perplexity / mutual information. | Relevant to `Pilot 000046` (prompt compression information loss; historical binding, see the path note above). Can benchmark at what compression ratio mathematical proofs lose crucial premises or negation operators. | Highly dangerous if applied unmonitored to mathematical manuscripts or code: dropping a single minus sign or quantifier alters the theorem. Must remain behind a strict semantic preservation test. |
| **[Representation Engineering (RepE)](https://github.com/andyzouman/representation-engineering)** | **Research Direction** | Reading and steering population-level model representations. | Useful for open-model weight steering experiments; inapplicable to hosted API endpoints. | A steering vector is a behavioral intervention, not a mathematical invariant or formal safety guarantee. |
| **[llm-attacks (GCG)](https://github.com/llm-attacks/llm-attacks)** & **[Prompt Guard](https://github.com/meta-llama/llama-cookbook)** | **Adversarial Red Team** | Gradient-based adversarial suffix search and input classifier. | Stress-tests PFP intake firewalls. Evaluates whether adversarial suffixes embedded in untrusted external text can cause PFP agents to bypass gate checks or alter ledger files. | Model-specific; suffix attacks on Llama 2 do not directly translate to API-hosted frontier models. |

---

## 6. Priority Implementation Matrix for PFP

```mermaid
flowchart TD
    subgraph Intake_and_Proposals["Intake & Proposals (Untrusted)"]
        A["sharpen / Prime -1<br/>Hypothesis Disciplinary Intake"] --> B["LeanCopilot / LLM Proposer<br/>Generates Candidate Proof / Action"]
    end

    subgraph Adversarial_Stress_Testing["Adversarial Stress-Testing"]
        ADV1["AutoPrompt<br/>Boundary Case Synthesis"] --> AB["Antibody Catalog<br/>_intelligence/antibodies/"]
        ADV2["llm-attacks (GCG)<br/>Adversarial Suffix Fuzzing"] --> AB
    end

    subgraph Evaluation_and_Witness["Evaluation & Witness (Deterministic Gates)"]
        B --> C["vLLM / SGLang<br/>Grammar & Format Enforcement"]
        C --> D["LeanDojo + Mathlib4<br/>Formal Lake Proof Elaboration"]
        C --> E["Sovereign Python/Rust Solvers<br/>Exact Rational Cochain Duality"]
        D --> F["Cryptographic Machine Receipt<br/>AuthorityEffect: None"]
        E --> F
    end

    subgraph Authorization_Gate["Authorization (Human / Final Policy)"]
        F --> G{"Human Author Review<br/>human-promotion-firewall"}
    end
```

### Order of Highest Leverage:
1. **LeanDojo + Mathlib4**: High technical return for grounding PFP obstruction mathematics in standard homological algebra while replacing fragile subprocess stderr parsing with structured proof-state transitions.
2. **AutoPrompt**: Immediate utility for generating edge-case fixtures and antibodies against the PFP pilot suite (Pilots 000041–000046).
3. **sharpen**: Lightweight conceptual intake pattern to enforce hypothesis framing and explicit verification criteria before running research bouts.
4. **vLLM / SGLang (Grammar Decoding)**: High utility only if running local inference clusters to enforce Symbol Game EBNF syntax at token generation time.

---

## 7. Claim Hygiene Compaction Envelope

1. **What this evaluation supports:**
   - Supports adopting LeanDojo for structured proof-state extraction and Mathlib4 for standardizing homological algebra definitions.
   - Supports utilizing AutoPrompt as an adversarial test generator to farm candidate failure cases for the antibody repository.
   - Supports treating token-level format enforcers (vLLM) and prompt-intake rewriters (sharpen) strictly as preflight formatting or proposal tools, not as verifiers or authorities.

2. **What this evaluation does not support:**
   - Does not support claims that prompt optimization techniques eliminate hallucinations or establish mathematical correctness.
   - Does not support using multi-agent voting (CivAgent, CatDock, CEO) as a substitute for sovereign, compiled gate verifiers.
   - Does not support applying unconstrained lossy compression (LLMLingua) to mathematical proofs or formal specifications.

3. **Narrowest defensible claim:**
   - Several of the cataloged tools provide actionable components for proposal generation, boundary testing, and grammar containment, provided each tool is strictly confined to its declared layer and verified by independent deterministic evaluators.

4. **Next test needed:**
   - Benchmark a discrete homological lemma in `c041_lean4_finite_lemma_proofs` using Mathlib4 chain complex definitions, recording the resulting axiom census via `lean4-axiom-audit`.

<!-- source: 16_current_types_and_learnings.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Current PFP types, capabilities and lessons"
kind: reference
audience: [engineers, coding-agents, researchers]
status: active
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp/domain/contracts/pfp_runtime.py
  - pfp/domain/stages/stages.py
  - pfp/domain/prompts/prompts.py
  - operads/contracts/typed_capabilities_v1.py
source_revision: 305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d
last_verified: 2026-10-22
verification_scope: mode sets rechecked and unchanged; typed-capability path and six wire classes rechecked at operads; PO035 token figures not re-counted; no test run
---

# Current PFP types, capabilities and lessons

The active application is `pfp`. Older `ow/...`,
`education.pfp` and `symbol_game` runtime paths in
historical manuals are not current command locations. Python orchestration and
both native Symbol Game crates share the existing boundaries; this update adds
documentation, not another framework.

Start with the [practical play guide](../_how_to_play/13_practical_pfp_and_discovery.md).
The tables below reference existing code. They distinguish wire/type validity,
host evaluation, captured evidence and admission rather than treating them as
interchangeable PASS labels.

## Prompt, stage and candidate types

| Existing type or function | Relevant fields or role | Source |
| --- | --- | --- |
| `PfpPromptTemplate`, `PfpTaskPrompt`, `PfpPrompt` | System/user text, task/case and response schema; template requires `[USER PROMPT]`. | [Runtime contracts](../../../../pfp/domain/contracts/pfp_runtime.py) |
| `PfpPreparedStage` | Prepared payload/wire body and integer `reserved_microusd`, bounded by the existing cap. | [Runtime contracts](../../../../pfp/domain/contracts/pfp_runtime.py) |
| `PfpStagePromptInput`, `PfpPipelineStep`, `PfpPipelineRun` | Stage assembly inputs; response/continuation; completed stages and terminal summary. | [Runtime contracts](../../../../pfp/domain/contracts/pfp_runtime.py) |
| `PfpStagePort`, `PfpPipelinePort` | Existing injected boundaries for dispatch, host evaluation and continuation. | [Runtime contracts](../../../../pfp/domain/contracts/pfp_runtime.py) |
| `PromptTemplate`, `PromptSlot`, `PromptPacket` | Slots and rendered text/schema with seed, template and controller bindings. | [Prompt models](../../../../pfp/domain/prompts/prompts.py) |
| `PacketEnvelope` | Task data, protected boundary, budget, candidate payload and witness data. | [Packet models](../../../../pfp/domain/prompts/packets.py) |
| `StageFile`, `StageController` | Ordered stages and prerequisites; stage 5 uses the host executor. | [Stage models](../../../../pfp/domain/stages/stages.py) |
| `Stage1Response` through `Stage11Response` | Stage-specific fields plus candidate/demo identity, policy and continuation. Stage 5 includes host verdict, exact checks and survivors. Stages 7 and 8 are separate `BaseModel` classes; the other nine extend `BaseStageResponse`. | [Stage models](../../../../pfp/domain/stages/stages.py) |
| `DemoSpec`, `DemoCatalog` | Stable seed IDs, exact seed/catalog hashes, declared modes and source path. Historical folder labels are not current directories. | [Seed models](../../../../pfp/domain/stages/demos.py) |
| `seed_candidate_schema(seed_id)` | Seed-specific JSON Schema, with structural fields rather than supplied answers. The witness is not a newly invented Pydantic class. | [Seed checks](../../../../pfp/infrastructure/pilot_runners/seed_checks.py) (line 613) |
| `GateResult` | `passed`, failure reasons and evidence computed from the actual candidate. Three separate classes share this name, in `mssn_checks.py`, `gate_checks.py` and `declaration_checks.py` under `pilot_runners/`; import the one that matches the checker. | [Seed evaluator](../../../../pfp/infrastructure/pilot_runners/mssn_checks.py) |
| `PipelineExecutionReceipt` | Completed-stage tuple, responses and final terminal; this is the existing result type, not a request for another receipt system. | [Pipeline use case](../../../../pfp/use_cases/execute_stage_pipeline.py) |
| `TerminalStatus`, `RefusalCode` | Typed outcomes including refusal, unavailable oracle, budget exhaustion and infrastructure failure. | [Result types](../../../../pfp/domain/kernel/result.py) |

For DEMO_07, the candidate fields are `potential` (three entries), `d0` (2×3),
`original` (two entries) and `residual` (two entries). The host binds the declared
problem, fixes the gauge and recomputes the residual. Exact rational strings
are supported where declared; floats/booleans are not interchangeable with
exact arithmetic. A structurally valid object still needs the host check.

**Worked DEMO_07 check.** `_check_exact_potential` in
[seed_checks.py](../../../../pfp/infrastructure/pilot_runners/seed_checks.py)
(lines 451-468) fixes the problem as

```text
d0 = [[-1, 1, 0],      edge 1: vertex 0 -> vertex 1
      [ 0,-1, 1]]      edge 2: vertex 1 -> vertex 2
c  = [2, -3]           observed edge values
```

It requires `potential[0] = 0` (code `GAUGE_NOT_FIXED` otherwise) and computes
`residual_e = c_e - (d0 g)_e`. A zero residual needs `-g0 + g1 = 2` and
`-g1 + g2 = -3`. With `g0 = 0` this gives `g1 = 2` and `g2 = -1`.

| Candidate | `(d0 g)` | Residual | Host result |
| --- | --- | --- | --- |
| `potential = [0, 2, -1]` | `[2, -3]` | `[0, 0]` | accepted |
| `potential = [0, 2, 0]` | `[2, -2]` | `[0, -1]` | `NONZERO_RESIDUAL` |
| `potential = [1, 3, 0]` | `[2, -3]` | `[0, 0]` | `GAUGE_NOT_FIXED` |

The third row has the right differences but a shifted potential. The gauge rule
makes the witness unique, so the host can compare it exactly. The candidate must
also echo `d0` and `original` exactly, and report the residual the host
recomputes. This table was derived by hand from the source on 2026-10-20; it is
not a test run.

## Mode capability map

These are finite deciding checks, not claims that every theory named in a mode
has been implemented or that every mode has been exercised in a live run.

| Modes | Current behavior and boundary |
| --- | --- |
| 2, 14 | Direct pipeline support: sealed source and predicted-refusal control. A correctly predicted refusal is a successful control, not candidate acceptance. |
| 1 | Declared glyph roundtrip and supported level-0/1 alphabet. |
| 4 | Prompt-attached procedural anti-op with harmful and benign controls; not automatic empirical antibody admission. |
| 5 | Existing typed instruction resources, dependency/colour checks and finite composition. |
| 7, 8 | Supplied finite permutation/braid and exact involution checks. |
| 9 | Actual fixed-target Lean elaboration and axiom audit, requiring its toolchain. |
| 10, 11 | Typed cemetery regression replay and an existing finite Adversary checker. |
| 12, 13 | Supplied simplicial/connection and relational lossless/dependency/confluence checks. |
| 16, 17 | Finite perturbation/repair and provenance/independent seed-witness checks. |
| 18, 19, 20 | Supplied exact MUB triad, finite two-mark separation and bounded proposer/adversary witnesses. |
| 3, 6, 15 | Explicitly unavailable model-internal or interactive hooks. |

Source sets at the 2026-10-20 pin: `EXECUTABLE_MODES = {1, 4, 5, 7, 8, 13, 19}` in
`pfp_mode_checks.py` and `ADDITIONAL_MODES = {9, 10, 11, 12, 16, 17, 18, 20}` in
`pfp_mode_additional_checks.py`, 15 of the 20 catalog modes. Modes 2 and 14 are
handled by the pipeline itself; 3, 6 and 15 have no executor and refuse with
`MODE_EXECUTOR_UNAVAILABLE`.

Conditional modes require inputs through `--mode-inputs`, a JSON object keyed
by mode number. Read the exact field checks in
[core mode checks](../../../../pfp/use_cases/pfp_mode_checks.py) and
[additional mode checks](../../../../pfp/infrastructure/pilot_runners/pfp_mode_additional_checks.py).
Missing inputs/tools must remain distinguishable from rejected mathematics.
The seed CLI supports a contiguous stage prefix, not arbitrary ordering or loops:
`run-seed --stages N` accepts N from 1 to 11, default 5
([pfp.py](../../../../pfp/entrypoints/cli/pfp.py) line 75).

## Reuse typed learning material

The existing
[typed capability contract](../../../../operads/contracts/typed_capabilities_v1.py)
supports six discriminated kinds:

| Kind / type | Concrete content |
| --- | --- |
| `skill` / `SkillWireV1` | Declared inputs/output, instruction resource, dependencies and guard. |
| `anti_skill` / `AntiSkillWireV1` | Existing bounded predicate, trigger, finding enforcement and fixtures. |
| `rule` / `RuleWireV1` | Trigger, predicate and response. |
| `helpful_pattern` / `HelpfulPatternWireV1` | Conditions, construction and example. |
| `anti_pattern` / `AntiPatternWireV1` | Failure, witness and repair. |
| `antibody` / `AntibodyWireV1` | Prompt resource and URI, two declared signals, harmful/benign examples and candidate pharmacy status. |

Digested guidance shares `DigestedLessonWireV1`: exact source resource/revision,
evidence excerpt, failed claim, counterexample, cause, correction, verification,
applicability and exceptions. This gives discovery a place in the existing
system. An anecdote does not require creating another framework or automatically
becoming a global rule.

The wire profile is `oewas.sorted-ascii-json.v1`, not an RFC 8785 claim. Contracts
remain `Unadmitted`; generating IDE Markdown does not activate a detector or
establish its accuracy. Reuse the existing compiler after changing a reviewed
typed source:

```powershell
python -m operads.infrastructure.typed_contract_compiler --repo-root . --check
python -m operads.infrastructure.typed_contract_compiler --repo-root . --write
```

## Discoveries and applied repairs

The [Adversary challenge runbook](../../../workflows/wf19_failure_derived_rule_transfer/pilots/runbooks/18_original_challenge_play.md) adds the
original-judge play route, actual IDE/OpenRouter outcomes and repairs to replay,
candidate progress, learning feedback and C023/C024/C027 checking. It keeps
finite witness acceptance separate from original experiment completion.

| Observation from the bounded work | Applied lesson or remaining limit |
| --- | --- |
| The model supplied the wrong candidate identity. | Render the selected identity in the model-visible schema, including negative controls; do not repair identity by transplanting another candidate's result. |
| Pricing refusal, HTTP 429 and ambiguous transport outcomes occurred. | Preserve safe diagnostic codes and unresolved accounting; missing cost is not zero and fallback is not implicit. |
| Offline fixtures had the right stage shape but no mathematical witness. | Use them for plumbing; a generic fixture cannot manufacture host acceptance. |
| A captured raw reply was changed. | Existing replay rejected the binding with zero provider calls; do not rewrite historical capture bytes. |
| Consolidation exposed import cycles, moved resources and omitted wheel assets. | Package ownership and installed resources need concrete checks; moving files alone does not establish a working application. |
| Some checks depend on native context, Lean or unavailable hooks. | Report an unavailable prerequisite truthfully, without declaring the mathematical claim false or fabricating a PASS. |

The [recorded consolidation results](../../../../pfp/documentation/pfp_consolidation_plan.md#bounded-implementation-handoff--2026-10-12)
contain the successful live/replay observation, failed attempts and outstanding
limits. This documentation update does not reissue those results as a new run.

The fixed grid and generator are retired. Reuse across tasks is a design goal;
the current evidence is finite. New tests should answer an improvement or
discovery question, produce a reusable lesson when warranted, and stay within
a declared budget. PFP may need additional engineering where observed failures
justify it.

<!-- source: 16_numbered_prompt_roles_and_po035_play.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Numbered Prompt Roles, Calculation Bindings and PO035 Play"
kind: reference
audience:
  - players
  - engineers
  - coding-agents
status: active
maturity: experimental
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp/infrastructure/numbered_prompts.py
  - workflows/wf20_derivation_loop_with_lift_grants/pilots/relational_spacetime/compact_checks.py
  - workflows/wf20_derivation_loop_with_lift_grants/pilots/relational_spacetime/compact_trials.py
  - pfp/infrastructure/yaml/prompts/templates/template_role_registry.yaml
  - pfp/infrastructure/adapters/pfp_frozen_replay.py
  - pfp/infrastructure/yaml/taxonomy/task_families.yaml
  - workflows/library/pilot_estate/evidence/po035_simplified_20261012
  - workflows/library/pilot_estate/evidence/po035_experiments_20261012
last_verified: 2026-10-20
verification_scope: paths, registry version and refusal codes checked against source at c419cc6beb; PO035 results are historical and were not replayed
---

# 16. Numbered prompt roles, calculation bindings and PO035 play

`AuthorityEffect: None.` The current research target is a small, reusable recipe:
put the complete seed in typed YAML, request one typed final answer, and check it
independently. A short public workpad is an optional offshoot. The PO035 results
below do not establish that this recipe is effective across tasks. They identify
specific ways a plausible prompt can fail.

## Discoveries from the bounded trials

The [compact rerun](../../../../workflows/library/pilot_estate/evidence/po035_simplified_20261012/README.md)
covered pilots 199–203: five runs, three calls per run, 56450 reported tokens and
$0 reported provider cost. All calls and host stages shared each pilot's $0.05,
120000-token and 180-second ceilings. All 15 replies ended normally, with no
truncation. All 15 nevertheless failed strict schema validation. The ten finals
never reached the unchanged finite mathematical judge.

Our layout description contained explanatory keys such as `root_required_only`
and `row_required_only`. Models copied them as literal response fields. Some
answers also emitted vectors as bracketed strings or copied type descriptions
instead of values. The replies copied the layout description despite its placement
instructions. No reply hit its token ceiling, so truncation does not explain these
failures; the effect of a higher ceiling is untested. A candidate correction is
the actual compact role schema with one precise nesting instruction; that
correction has not yet been dispatched or demonstrated.

All five public workpads were refused, so every final received only the declared
missing-workpad note. This round supplies no evidence for valid workpad assistance.
Two independent Codex agents reviewed all ten finals without current arm/model or
host-verdict metadata. None met its full analytical goal. One causal answer had
all six finite witness values correct, but a malformed contract and an incomplete
refinement theorem. Useful arithmetic in an invalid packet is retained as partial
evidence, never converted into an accepted result.

The [preceding experiment](../../../../workflows/library/pilot_estate/evidence/po035_experiments_20261012/README.md)
ran five scratchpad, five temperature and five logit-bias cases: 40 calls,
198952 tokens and $0.017035 reported cost, all within their per-run caps. Eight of
ten larger public workpads were truncated. Only five of thirty final packets were
schema valid; independent review found critical mathematical errors in all five.
Format-only logit bias was requested, not internally attested, and did not produce
an accepted finite witness. Temperature samples do not establish a preferred
temperature. Five attention-head cases were unavailable and made no calls; they
were not simulated into results. The compact rerun changes a bundle of ingredients,
so historical differences cannot isolate the cause of an improvement or failure.

Typing an input defines a contract and can narrow accepted outputs. It does not
by itself constrain the provider's decoding. Provider-enforced structured output,
host schema validation, mathematical checking and informal analytical review are
different mechanisms and must have separate receipts.

## New experimental types and their limits

These are runtime schema profiles and metadata from the compact PO035 experiment,
not additions to the canonical PFP EBNF or new globally admitted policies.

| Type or identity | Shape and invariant | What it does not establish |
| --- | --- | --- |
| Prompt role | Stable `PFP-T####` plus immutable semantic version. | A new role is not a new mathematical task family. |
| Recipe | Separate `PFP-R####` binding exact role versions, order and limits. | A recipe does not silently select the newest template. |
| Rendered instance | Pilot, role/recipe version, validated run ID and hashes of seed, system, user and schema. | A new seed or run ID is not a new template version. |
| Public workpad | `derived_under_policy`, own `prompt_id`, up to three records and bounded `open` obligations. Each record has `field`, `expression`, `result`. | Schema validity does not make a workpad's public calculation correct. |
| Calculation binding | For each certificate field: exact `carrier`, bounded public `expression`, and a `result` with the original field type. | Matching results do not evaluate the expression or establish a theorem. |
| Typed final | SPK envelope with one derivation row, one certificate and corresponding calculations. A typed refusal has both nullable witness fields set to null. | Refusal is a useful scoped outcome, not task success. |
| Split verdict | Separate schema, binding, finite-certificate and analytical statuses. | Valid JSON or repeated values do not imply finite acceptance. |

The ingress rejects duplicate keys, markdown fences, additional fields, wrong
identities and native-type substitutions. An integer cannot be a float or boolean;
a rational vector cannot be a string that only looks like a list. Each final
calculation result must agree exactly in type and value with its certificate field.
The field's carrier distinguishes, for example, a metric star from a separate
cochain triangle, or projected full dynamics from residual-only dynamics.

No private reasoning channel is required. Workpads are short public calculation
records. Invalid, cross-pilot or cross-run workpads cannot become final context.
Host mutations separately test a broken calculation binding and a wrong finite
value with matching fields. Those targeted fixture checks passed; no live packet
in this rerun passed ingress, so they are not live-model success receipts.

## Choose a role without multiplying templates

The former `prompts/versioned/` directory and its README are no longer on disk at the
2026-10-20 pin. The current owner is the unversioned
[template role registry](../../../pfp/infrastructure/yaml/prompts/templates/template_role_registry.yaml)
(`version: 1.0.4`, profile `RELATIONAL_SPACETIME_EXPERIMENTAL_CANDIDATE`), which names
`template_pfp_t0001.yaml` to `template_pfp_t0003.yaml` and `template_pfp_r0001.yaml`; the
[prompts README](../../../pfp/infrastructure/yaml/prompts/README.md) says
historical versions are kept in Git history rather than version directories. The table below names the frozen experiment's
original v1.0.0 identities; versions 1.0.1, 1.0.2 and 1.0.3 remain separate profiles:

| Exact ID | Role | Input and carry |
| --- | --- | --- |
| `PFP-T0001-v1.0.0` | `SINGLE_SHOT` | Verbatim seed, task contract and bounded procedural hints; no prior reply. |
| `PFP-T0002-v1.0.0` | `PUBLIC_WORKPAD` | Same seed, at most three short public field records; no control output. |
| `PFP-T0003-v1.0.0` | `FINAL_FROM_WORKPAD` | Same seed and only a validated own-run workpad, if present. |
| `PFP-R0001-v1.0.0` | Measurement recipe | One single-shot control and a two-call workpad/final arm sharing one cap. |

This is an experimental candidate, not a new production default. Use a new
semantic role ID only for a genuinely different role. Preserve published versions
and implementations. Breaking schema, scope or carrier changes increment MAJOR;
compatible capabilities increment MINOR; contract-preserving wording or renderer
corrections increment PATCH. Even PATCH changes require fresh hashes and evidence.
There are no `latest` aliases. Supersession and deprecation are recorded in a new
registry version rather than rewriting the old one.

For offline inspection of the actual registered input:

```python
from pfp.infrastructure.numbered_prompts import build_prompt

prompt = build_prompt("pilot_0000199", 1, run_id="documentation_example")
print(prompt["user_prompt"])
```

This performs no provider call. The current renderer accepts the five registered
PO035 pilot IDs; it is not a general arbitrary-seed API. A broader reusable seed
wrapper remains a research target. Never overwrite a historical seed or renderer
to make a retained experiment appear successful.

The six frozen v1.0.0 files moved byte for byte to the canonical resource owner;
the old Education PFP application directory no longer exists. At the 2026-10-20 pin
those v1.0.0 resources are no longer in the working tree either:
`read_frozen_prompt_source` reads packaged data when present and otherwise the Git
object at commit `56e1e552c5`, and returns `FROZEN_SOURCE_UNAVAILABLE` when neither
exists ([pfp_frozen_replay.py](../../../pfp/infrastructure/adapters/pfp_frozen_replay.py)
lines 53-75). Copies also remain inside the evidence bundles under `frozen_sources/`
and `source_snapshot/`. Original paths in
retained receipts and snapshots remain historical identities. Explicit readback
uses `read_frozen_prompt_source` in the existing frozen replay adapter; it checks
the original digest and refuses missing or altered resources. Full historical
replay still uses its retained implementation and evidence bundle.

The displayed current API selects v1.0.3 and renders with the current Atlas PO035
paper, including the unchanged section-5 excerpt used by pilot 201. It has new
registry/role/recipe identities and the separate
`po035_simplified_v1_0_3_20261012` run namespace. Instructions, schemas, original
seeds, scope and limits are unchanged; no new model result is claimed.

> **Status at `201dc8d` (2026-10-15).** `pfp/infrastructure/numbered_prompts.py`
> now selects v1.0.4 (`PFP-R0001-v1.0.4`, run namespace
> `po035_simplified_v1_0_4_20261013`), while the versioned prompts README still
> names v1.0.3. See the [pilot status](../README.md#pilot-status-at-201dc8d-2026-10-15).
>
> **Status at `c419cc6beb` (2026-10-20).** `numbered_prompts.py` lines 33-41 still select
> `PFP-R0001-v1.0.4` and pin the registry by SHA-256 (`REGISTRY_SHA256`). The versioned
> README is gone, so the v1.0.3 mismatch no longer exists on disk. The registry lists
> only v1.0.4 roles, each superseding v1.0.3.

Version 1.0.2 retained its older full-paper pin and refused current-paper drift
with `VERSIONED_PROMPT_INPUT_CHANGED` (historical; no v1.0.2 profile is on disk at the
2026-10-20 pin). In the current code `_registry()` raises `PROMPT_ROLE_REGISTRY_CHANGED`
when the registry digest differs and `VERSIONED_PROMPT_INPUT_CHANGED:<path>` when any file
listed in its `file_sha256` map differs (`numbered_prompts.py` lines 128-137). Never repin it, substitute the current
profile for an old run, or silently load old paper bytes. The current-source
checks and installed-wheel exercise are offline construction evidence only;
historical campaign replay still requires its bound source and runtime.

## Ways to play with these findings

Each row below states whether it was played, checked locally or only proposed.
Keep one declared carrier, seed, checking rule and budget for each game.

| Game | Player's move | Referee and current status |
| --- | --- | --- |
| Same seed, single shot | Answer the complete seed once inside the typed contract. | Played on five PO035 tasks; all contracts refused. Repair the prompt representation before claiming a default. |
| Short public workpad | Record up to three calculations, then answer using only the valid own-run record. | Played on five tasks, but all workpads refused; assistance was unavailable. |
| Calculation/carrier matching | Bind each answer field to its stated carrier and calculation; challenge a copied value or mismatched type. | Strict local positive and negative controls passed. Displayed expressions still need mathematical checking. |
| Conservation counterexample | Derive residual-only balance and full projected dynamics on the same fixture; locate a source term before claiming conservation. | Existing `microscopic_defect_current_derivation` family, pilot 200. Live analytical attempts remain incomplete or incorrect. |
| Transport and curvature | Compare direct and composite typed transports, then separate an identity control from curvature. | Existing `covariant_relational_spine_derivation` family, pilot 201; positive obstruction is not supplied by terminology alone. |
| Two-carrier metric game | Change an intrinsic triangle-star metric while separately checking a cochain quotient and its degree. | Existing `metric_cochain_bridge_derivation` family, pilot 202; mixing the two carriers remains an observed failure. |
| Obstruction versus stopping | Supply exact primal/dual witnesses, one continuing system and a separately declared stopping policy. | Existing `obstruction_terminal_policy_derivation` family, pilot 203; static obstruction alone is not a halting rule. |
| Temperature or logit variant | Change only the declared decoding parameter; keep seed, contract and judge fixed. | Earlier cases ran; no accepted finite result or preferred setting was established. Logit enforcement was not internally attested. |
| Emoji or hieroglyph variant | Propose an explicit reversible symbol map, pin its decoding, and compare with the ordinary-text control. | Proposed offshoot only in this round. No new glyph or head-intervention result is claimed. |

The fifth existing PO035 family, `causal_refinement_derivation` in pilot 199,
asks for a conditional limiting cone statement and a separate exact witness.
An upper bound is not a sharp propagation theorem. The five family tokens are
already present in the runtime taxonomy; this documentation does not mint new
bedrock tokens or promote experimental types into grammar rules.

## Replay, learning and the next small round

From the repository root:

```powershell
.venv/Scripts/python.exe -m pfp.infrastructure.adapters.pfp_frozen_replay --bundle workflows/library/pilot_estate/evidence/pfp_ownership_migration_20261012 --profile compact-three-stage
.venv/Scripts/python.exe -m workflows.library.pilot_estate.evidence.po035_simplified_20261012.verify_manifest
```

Replay uses the 32 dispatch-pinned source files plus three separately retained
eager-import dependencies captured at closeout with clean Git-base provenance.
It preserves old prompt versions even after the registry grows. It verifies the
15 retained calls without contacting a provider; it does not promise identical
future hosted text. The [evidence report](../../../../workflows/library/pilot_estate/evidence/po035_simplified_20261012/README.md)
links raw replies, receipts, reviews, replay and the full manifest.

First test the exact-output-contract correction on five single-shot packets under
the same caps, with the same seeds and judge. Require valid shapes before adding
a workpad comparison. Then count typed field bindings, finite acceptance and full
analytical obligations separately. Candidate antibodies should target a measured
failure, avoid fixture answers and pass new-task positive/negative controls before
admission. No learning was automatically admitted in these campaigns. Only targeted
local checks and offline replay were run; no full canonical or hosted CI was run.

The recorded results above use frozen version `1.0.0`. The ownership cleanup added an undispatched `1.0.1` relocation version and moved active research code beside the pilots. See [runtime ownership and replay](17_runtime_ownership_and_replay.md).

<!-- source: 17_runtime_ownership_and_replay.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Runtime Ownership and Historical Replay"
kind: reference
audience: [players, engineers, coding-agents]
status: active
maturity: experimental
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp/README.md
  - workflows/wf20_derivation_loop_with_lift_grants/pilots/relational_spacetime
  - pfp/use_cases/pfp_calculation_contracts.py
  - pfp/infrastructure/adapters/pfp_frozen_replay.py
  - workflows/library/pilot_estate/evidence/pfp_ownership_migration_20261012
last_verified: 2026-10-20
verification_scope: module paths, CLI flags, stage executors and linked files checked at c419cc6beb; no command or test was run
---

# 17. Runtime ownership and historical replay

AuthorityEffect: None.

> **Source check (2026-10-20, pin `c419cc6beb`).** Every `python -m` module and every flag in the commands below exists at the pin, with two corrections made in place: the C059 matrix module is now under `adversary.tests.pilots`, and the stage numbering for `assemble` is restated against the current 11-stage controller. The Paper 008 and Paper 002 links now point to the Atlas `015_pfp` deposits. `finite_gauge/sign_graph.py` and `finite_gauge/frontier_search.py` still have the same SHA-256 as the Paper 002 copies. The numbers in this page (40, 15 and 25 replay calls, 106 modules, 12 collisions, 111 contracts, 28 controls) are historical observations from 2026-10-12 and earlier; they were not re-counted.

PFP research identifiers are provenance, not application boundaries. A paper
number such as PO035 belongs in a seed's citation and evidence record. Active
code for that research is discoverable as
`workflows/wf20_derivation_loop_with_lift_grants/pilots/relational_spacetime`, with
`tasks`, `finite_checks`, `trial_prompts`, `parameter_trials`, `compact_prompts`,
`compact_checks`, and `compact_trials` modules.

The Symbol Game engine owns shared prompt assembly, bounded stage orchestration,
provider/budget adapters, calculation/workpad contracts, exact typed agreement,
and frozen-runtime execution. Task-specific seeds and independent mathematical
judges stay beside the pilots. Calculation agreement checks type and value,
including nested arrays; it does not prove an expression or a theorem.

Other ownership repairs remove numbered runner filenames, move challenge and
judge-audit compositions beside the pilots, separate executable normal-form code
from YAML/SQL assets, retire duplicate canonical-type monoliths, and replace the
type census's legacy alias search with exact current paths. The
[package ownership map](../../../pfp/README.md) gives the direct entry points.

The public `pfp.infrastructure.UnifiedPfpDemoRunner` name resolves
to the same class as `infrastructure.pilot_runners.pilot_dispatch`. It does not
load a retired `demo_runners` module or introduce a replacement implementation.
For example, an unsupported demo remains an explicit refusal:

```python
from pfp import DemoCatalog, DemoSpec
from pfp.infrastructure import UnifiedPfpDemoRunner

catalog = DemoCatalog(demos=[DemoSpec(
    id="unregistered-example", title="Unknown demo", seed="public input")])
result = UnifiedPfpDemoRunner().run_all(catalog)[0]
assert result.terminal_status == "Refused" and not result.all_passed
```

This checks public API use, not completion of a demo or its original protocol.
Registered runners retain their existing resource, native and historical-context
requirements. A successful package import does not establish that every lazy
public name resolves; the installed probe exercises the public runner itself.

The retired `demo_003` aggregate previously returned `Exact` from three literal
success flags: a twelve-demo census, a zero Regge deficit and a cohomology
nilpotency claim. None executed its asserted check. The current facade retains
those obligations as failed checks with explicit reasons; it does not promote
the retained MUB6/Regge illustration or retired cohomology scenario into evidence.
`RunDemoUseCase.run_pilot` now reads the real receipt's `all_passed` field, so
a refused demo cannot become a passing pilot through a missing-attribute default.

```powershell
python -m pfp.entrypoints.cli.pfp run-demo demo_003
python -m pfp.entrypoints.cli.pfp run-demo demo_001
```

The first command refuses with exit 2 and lists the unmet original checks.
The second executes the existing gate controls. Neither is an LLM experiment.
Use `symbol-game demo list` to select a current named scenario explicitly;
its result is scoped to that scenario, not a replacement for the original
twelve-demo aggregate or its mathematical obligations. Historical artifacts,
fixtures and prior reports remain unchanged.

The consolidated application owner is `pfp`, merged on main in
PR #829. This cleanup follows that owner and does not recreate the retired apps.
Its current inventory records 106 model/enum modules and 12 public-name
collisions across the combined package. Distinct records remain under semantic
review; equal names do not establish interchangeable contracts. The move does
not establish that one prompt works for every task.

One remaining contract mismatch is explicit: pilot `0000000` has recorded
`pfp.dossier-response.v1` refusals, while its old roundtrip test expects
`pfp.pilot-response.v1`. The artifacts and test remain unchanged. Resolving that
lesson/dossier boundary belongs to the remaining application absorption.

Prepare a numbered-stage prompt through the current public command:

```powershell
python -m pfp.entrypoints.cli.pfp assemble --demo-id demo_002 --stage 1
python -m pfp.entrypoints.cli.pfp assemble --demo-id demo_002 --stage 1 --seed-json public-task.json --json
```

`public-task.json` supplies public prompt data, for example
`{"seed": "State the finite task and its declared inputs."}`. The default output
shows the actual demo/stage and system, user and schema hashes. `--json` returns
the existing `PromptPacket`, including `system`, `user` and `response_schema`;
it contains the supplied prompt data, so choose inputs intended for the model.
For model stages 1–4 and 6–8, the copied schema binds `demo_id` to the requested
identity. Its remaining stage requirements and source YAML stay unchanged;
stage 0 and host-only stage 5 retain their existing empty model schema.
(Stage numbers corrected 2026-10-20: `assemble` now accepts stages 0 to 11
(`STAGE_COUNT = 11`). [controller.yaml](../../../pfp/infrastructure/yaml/stages/controller.yaml)
marks stages 2, 3, 4, 6 and 11 as model stages and 1, 5, 7, 8, 9 and 10 as host
stages. `AssemblePromptUseCase` loads a model schema for every non-host stage and
for stage 1, whose file carries a repair-turn schema; stage 0 and the other host
stages get an empty schema ([assemble_prompt.py](../../../pfp/use_cases/assemble_prompt.py)
lines 42-58). The CLI help text still says "Stage index (0-8)".)
Assembly performs no model dispatch or independent task checking. A valid
response shape still needs the selected stage's host checks. The existing
schema hash uses Python's dictionary representation, not RFC 8785 serialization.

The numbered prompt roles have an opt-in, **undispatched** `1.0.2` relocation
version. Its instructions and output contract are unchanged from the failed
`1.0.0` experiment. Updating module ownership does not establish better model
results. Original versions, raw replies, and verdicts retain their exact bytes.

The previous current renderer selected append-only `1.0.3`, which binds the current
Atlas paper while preserving its unchanged section-5 excerpt, original seeds,
participant contracts and limits. The `1.0.2` files and paper pin are unchanged;
they still refuse current-paper drift. Current installed-resource rendering and
historical campaign replay are separate checks. No new provider campaign or
improvement claim follows from the loading repair.

The final pilot-owner move selects append-only `1.0.4` for current relocated
task/source paths. Original v1.0.0-v1.0.3 files and records are unchanged. This
resource relocation does not create another provider trial or accuracy result.

Run historical records through their pinned runtime, without recreating legacy
imports in the active application:

```powershell
.venv/Scripts/python.exe -m pfp.infrastructure.adapters.pfp_frozen_replay --bundle workflows/library/pilot_estate/evidence/pfp_ownership_migration_20261012 --profile scratchpad-temperature-logit
.venv/Scripts/python.exe -m pfp.infrastructure.adapters.pfp_frozen_replay --bundle workflows/library/pilot_estate/evidence/pfp_ownership_migration_20261012 --profile compact-three-stage
.venv/Scripts/python.exe -m pfp.infrastructure.adapters.pfp_frozen_replay --bundle workflows/library/pilot_estate/evidence/pfp_ownership_migration_20261012 --profile five-final-prompts
```

These profiles verify 40 experiment calls, 15 compact-round calls, and 25 source
calls plus five reviewed final prompts, respectively. Frozen bytes are checked
before execution in a disposable scratch directory; Python socket access is
blocked before historical modules import. No provider call or prompt repair is
part of replay. Current-source replay continues to refuse source drift.

## Audit the current original judge packets

The existing audit runner lives in
`workflows.wf23_judge_packet_custody_audit.pilots.judge_packet_audit`; its current task tree is
`pfp/tests/demo_004`. Select the packages needed for the question.
For a source-only inspection of the retained Hodge packet:

```powershell
python -m workflows.wf23_judge_packet_custody_audit.pilots.judge_packet_audit.audit --repo-root . --packages C014 --skip-execution --out "$env:TEMP/c014-audit-new" --work-dir "$env:TEMP/c014-audit-work-new"
```

Choose fresh output/work directories to retain earlier audit packets. Inspect
the selected package record, `summary.json` and `run_info.json`; successful
collection is not a verdict that the judges are sound. `--skip-execution` keeps
checker/solver execution unavailable in the report. Omit it only for a deliberate
bounded execution of the selected checkers; the audit makes no model calls.
An unknown or empty package selection refuses instead of reporting an empty audit.

Current descriptors and source-tree checks use the current owners. Static
analysis also recognizes retained historical import spelling so it can report
checker dependencies without rewriting those source files. That recognition
does not install old module aliases or make an unavailable historical checker
executable. Original task, judge, case, commitment and recorded audit bytes stay
unchanged; original scientific protocols remain separate obligations.

## Current catalog demos through PFP

`symbol-game demo run` keeps the catalog's original fixtures and
host judges. Offline execution remains a deterministic fixture replay. Live
proposals use the shared PFP envelope and accounted OpenRouter gateway, with
the existing trace retaining the actual provider response bytes. A valid PFP
envelope only admits the answer to the host judge; it does not certify it.

Select a model and explicit output, call and financial limits. For example,
this deliberately permits only one provider attempt:

```powershell
python -m pfp.entrypoints.cli.symbol_game demo run demo_3 --live --model YOUR_MODEL_ID --output-dir "$env:TEMP/demo3-pfp-one" --max-output-tokens 1024 --max-provider-calls 1 --max-estimated-cost-microusd 4000
```

Use a new output directory each time. The estimate is not a vendor-enforced
maximum bill. The existing hard-budget option requires transport maximum
liability and can refuse when it is unavailable. Missing policy, invalid PFP
bindings, exhausted allowances and unknown costs stop execution; they never
select a fixture or a new budget. The demo 3 runner still requests its original
host matrix, so the one-call example normally stops before matrix completion.
Its retained transcript reports the attempted turn and refusal, not a completed
experiment. No fixed grid or repeated paid campaign is required.

```powershell
python -m pfp.entrypoints.cli.symbol_game demo run demo_3 --output-dir "$env:TEMP/demo3-offline"
python -m pfp.entrypoints.cli.symbol_game demo verify "$env:TEMP/demo3-offline/receipt.json"
```

The package-root `python -m pfp` exposes a different command set;
use the explicit module above or the installed `symbol-game` entrypoint.
Successful live verification remains an integrity check, not model replay or
an efficacy claim. Preserve old output directories and run old artifacts with
their pinned implementation; do not change their hashes to fit current code.

## Current matrix integration and original judges

The C051-C055 and C059 integration harnesses use the same accounted PFP helper
as current matrix execution. Their original solvers and independent judges stay
at their existing owners. A synthetic reply must carry the actual prepared
task/attempt/input binding before its answer can reach a judge. SQLite replay
checks the retained answer against those judges without calling a provider.
This is fixture integration, not evidence of a model solving the original task.

When migrating a harness, let its fixture solver read the actual transmitted
public case. Falling back to the first case or returning a precomputed answer
can hide a broken prompt route. Pair a valid bound reply with malformed and
wrong-binding replies that must stop before the original judges. Declare fixture
model admission and prices as synthetic; an outdated vendor allowlist is not a
reason to shrink the original case set or token limit. The current matrix
controls demonstrate this procedure without claiming live model performance.

The old `AdversaryMatrixTransportAdapter` is retired. It kept a second post-hoc
float budget, collapsed conversation fields, and manufactured a replacement
provider response. Current callers inject an existing gateway directly into
`synthesis_matrix.run_matrix` or `formal_matrix`; they do not patch a private
`_transport` on an obsolete wrapper. Original provider bytes, known/unknown
cost and the PFP check remain separate from the answer sent to the judge.

For an explicitly authorized one-case trial, select a current model and make
the smaller output bound visible. This example changes C059's original
8,192-token protocol to a bounded 512-token demonstration:

```python
from dataclasses import replace
from pathlib import Path
from pfp.infrastructure.pilot_matrix import make_pilot_gateways
from pfp.infrastructure.synthesis_matrix import run_matrix
from workflows.wf11_dual_certificate_synthesis.pilots.c059_sql_null_total_query_synthesis.run_c059_matrix import SPEC

model = "<explicit authorized OpenRouter model>"
spec = replace(SPEC, cases=SPEC.cases[:1], max_tokens=512,
    models=[{"id": model, "name": model}],
    notes={"scope": "one-case bounded trial", "original_max_tokens": SPEC.max_tokens})
gateways = make_pilot_gateways([model], max_output_tokens=512,
    max_estimated_cost_microusd=5000, max_calls=1,
    accounting_path=Path("c059-one-case.sqlite3"))
summary = run_matrix(spec, Path("c059-one-case-results"),
    gateways=gateways, pause_s=0)
```

Use a fresh result directory and retain the gateway/ledger for continuation.
An unknown or ambiguous bill stops further sends; a new wrapper cannot reset
the allowance. The estimated policy is not a vendor-enforced bill ceiling.
Preserve the original 8,192-token setting and full case set as separate protocol
obligations. A smaller trial and successful local reference solver do not close
those obligations or establish neural performance.

## Numbered seed stages and refusal replay

The [numbered-stage runbook](../../../pfp/documentation/pfp_seed_execution.md)
uses the same accounted PFP boundary for `pfp run-seed`. Select explicit model,
call, output-token and financial limits. Start with the shortest useful prefix;
Stage5 remains the independent host verification step. Original stage prompts,
mode inputs and decoding stay inside the bound task/reply exchange. Adding a
provider `response_format` constraint would change that original protocol, so
this migration does not add one.

Replay the failure path as well as a successful candidate. During this migration,
the live checker correctly refused malformed JSON, but replay indexed an absent
`answer` and raised `KeyError`, losing its known-cost observation. The adapter
now extracts an answer only after schema/binding success. The existing
`test_refused_shape_replay_retains_original_failure_and_known_cost` control
covers malformed JSON, wrong bindings and invalid Unicode: the original refusal,
cost and captured bytes survive with zero replay sends.

Keep confirmed pre-send refusal separate from an ambiguous dispatched attempt.
The former preserves the known subtotal; missing billing after a send remains
unknown and stops later stages. Current capture JSON uses an explicit ASCII
escape profile so rejected Unicode can be retained, while provider bytes remain
exact. Historical capture serializers and hashes are unchanged. Partially
written interrupted captures are retained for inspection; automatic replay or
continuation of them is not claimed. These controls establish failure handling,
not mathematical acceptance or improved model performance.

## Current PO035 research loops through PFP

The derivation and experiment adapters now prepare and check the actual model
reply through the shared PFP task-turn contract. The existing durable SQLite
ledger and killable subprocess deadlines remain their provider boundary. The
original prompt, seed, temperature, logit intervention, output limit and observer
remain in force; the original proposal is carried inside the bound PFP answer.
No provider `response_format` is added to these experiments. A valid envelope
only admits a proposal to its original scientific judge.

Live entrypoints require an explicit model, selected pilot and fresh output
outside the historical pilot estate. The default derivation still allows five
loops; this smaller example selects one, so it does not complete that protocol:

```powershell
python -m workflows.wf20_derivation_loop_with_lift_grants.pilots.relational_spacetime.baseline --run pilot_0000199 --model YOUR_FREE_MODEL_ID --loops 1 --output "$env:TEMP/po035-current-one"
python -m workflows.wf20_derivation_loop_with_lift_grants.pilots.relational_spacetime.baseline --replay --pilot pilot_0000199 --output "$env:TEMP/po035-current-one"
```

The selected model must satisfy the existing zero-price and decoding capability
checks. Each pilot retains the original limits: at most five proposals, 120,000
provider tokens, 180 seconds and USD 0.05. Scratchpad, temperature/logit and
compact profiles keep their respective four, two and three stages. An uncertain
send or unknown bill stops the loop; the output retains both known cost and the
unsettled reservation. These local accounting limits are not provider-enforced
maximum-liability caps. No automatic retry or budget reset follows a stop.

Compact runs retain preparation and source-drift refusal before dispatch:

```powershell
python -m workflows.wf20_derivation_loop_with_lift_grants.pilots.relational_spacetime.compact_trials prepare --model YOUR_FREE_MODEL_ID --output "$env:TEMP/po035-compact-prep"
python -m workflows.wf20_derivation_loop_with_lift_grants.pilots.relational_spacetime.compact_trials run --pilot pilot_0000199 --model YOUR_FREE_MODEL_ID --preflight "$env:TEMP/po035-compact-prep/preflight.json" --output "$env:TEMP/po035-compact-current"
python -m workflows.wf20_derivation_loop_with_lift_grants.pilots.relational_spacetime.compact_trials replay --pilot pilot_0000199 --output "$env:TEMP/po035-compact-current"
```

`parameter_trials run scratchpad|temperature|logit` likewise requires `--pilot`,
`--model` and `--output`; `replay` uses that same output and sends nothing. Logit
keeps its pinned Qwen model/tokenizer and refreshes public endpoint prices before
dispatch. `typed_signals --run` accepts `--prior-run` for a prior baseline capture
and subtracts that pilot's spent budget. Its default remains the historical
baseline. Exhausted or unreconciled prior work cannot receive a fresh allowance.

Current v2 replay rechecks the actual raw reply, PFP bindings, ledger and original
observer. Current source drift refuses; original v1 captures and snapshots retain
their bytes and use the frozen replay commands above. Malformed completion text
has an explicit refusal, not a missing-answer crash. Finite fixture controls do
not establish model efficacy, the PO035 analytical claims, complete Adversary
accounting integration or completion of the original campaigns.

Two implementation lessons are now exercised by the current controls. A host
observer that writes insertion-order-sensitive YAML must receive the same
serialized receipt order during capture and replay; equal JSON mappings alone
do not ensure equal YAML bytes. Normalize the new version's handoff, never old
evidence. Also commit observed provider usage before raising a terminal stop:
raising inside the ledger transaction rolls that observation back. Duplicate
generation IDs still refuse admission and retain a reservation; preserving their
reported liability does not turn them into an accepted independent generation.

## Governed research proposals through PFP

The [two governed research CLIs](../../099_project_sentinel/001_fully_governed_and_auditable_agentic_ai_systems/README.md#current-bounded-research-runner)
reuse one accounted gateway for their original stress and solver-coupling
experiments. A proposal travels as a string inside the checked PFP answer, then
passes unchanged to its original strict parser and perimeter. Declaration key
order affects that parser's verdict; a parsed and normalized JSON object is not
an equivalent transport for this experiment.

The original nine scenarios, four graphs, task prompts and witness bindings
remain. Both comparative arms spend the same allowance. Operational/PFP refusal
does not count as mathematical rejection, and uncertain cost or dispatch stops
the remaining arms. New reports expose evaluated denominators, unattempted arms
and actual raw exchanges. Offline fixtures remain explicitly classified; no new
live-model result or original-protocol equivalence follows from a synthetic pass.

The existing DDA bridge reads the retained exact-repair and residual-projection
source leaves from their current archive location. It copies neither solver,
does not alter archived bytes and retains the original G4 unprojected-tree
obligation. These are checkout-local research dependencies. All current reports
use a fresh explicit output directory; historical metrics and judges are retained.

## Run a pilot through the numbered stages

The existing `ExecuteStagePipelineUseCase` has two PilotAggregate entrypoints.
`run_for_pilot(pilot)` returns the current pipeline receipt, including stage
responses and the host verdict. `execute_pilot(pilot)` runs the same path and
returns an updated pilot summary. Choose the return type you need; calling both
would execute the pipeline twice.

```python
# pipeline is the existing use case with storage, provider, catalog and host verifier.
result = pipeline.run_for_pilot(pilot)
if result.is_err:
    print(result.unwrap_err())
else:
    receipt = result.unwrap()
    print(receipt.completed_stages, receipt.final_terminal_status)
    print(receipt.stage_responses.get(5))
```

Both entrypoints preserve the same original prompt and pilot/checker identity.
The updated summary records current pipeline progress and clears a previous
answer/evaluation. Completing stages is distinct from establishing a new answer
under the pilot's answer checker. A stopped run cannot inherit an old ACCEPTED
answer. Inspect the current receipt for the stage candidate and independent host
result. The original pilot and historical files remain unchanged.

A new pipeline summary also clears the retained `response` field. The original
pilot keeps that reply for explicit offline rechecking; evaluating the new summary
cannot silently reuse it as the new run's answer.

## Pilot transitions retain observations

`PilotAggregate.with_transition` copies an existing pilot and applies explicit
changes. It no longer invents an execution-evidence string for PASS/COMPLETED or
fills an absent observed answer from the oracle. Successful execution states
require nonblank supplied or retained evidence. ACCEPTED requires an observed
answer consistent with the original checker obligation; metadata alone cannot
provide it. This local consistency check does not authenticate an evidence string.

Omitting `extracted_answer` retains the previous observation; explicitly passing
`extracted_answer=None` clears it. A rejected copy transition leaves the source
unchanged. The mutating `record_execution` and `evaluate_result` methods also
validate their proposed changes before updating the original pilot, so catching
an invalid evaluation cannot leave it marked ACCEPTED.

The evaluation use case retains the existing gate's observed answer for both
accepted and rejected proposals, and clears stale answers when no observation
is available. Valid checker representations keep their meaning: for example,
the determinant checker returns a `{"det": n}` observation against a scalar
oracle, and the epistemic checker permits its existing case-insensitive reason
match. Preserve those observations instead of replacing them with the expected
answer or refusing a valid result only because its representation differs.
Original checkers, historical responses and scientific protocols retain their
owners and bytes. These repairs establish state consistency, not execution of
every pilot or completion of the PFP/Adversary migration.

## Evaluate an existing typed pilot response

The existing document models now carry a response through conversion to the
pilot aggregate and into its evaluator:

```python
from pathlib import Path
from pfp.domain.types.pilot_spec import PilotSpec
from pfp.domain.types.seed_prompts import SeedPrompt
from pfp.domain.types.pilot_response import PilotResponse
from pfp.use_cases.evaluate_pilot import EvaluatePilotUseCase

spec = PilotSpec.from_yaml(Path("spec.yaml").read_text(encoding="utf-8"))
seed = SeedPrompt.from_yaml(Path("seed.yaml").read_text(encoding="utf-8"))
response = PilotResponse.from_yaml(Path("response.yaml").read_text(encoding="utf-8"))
pilot = spec.to_aggregate(seed, response)
result = EvaluatePilotUseCase().execute(pilot)
if result.is_err:
    print(result.unwrap_err())
else:
    print(result.unwrap().evaluation_status.value)
```

Conversion checks the existing pilot, request and checker identities, retains
the original response and starts local evaluation as NOT_RUN. A response's
stored PASS/ACCEPTED label or extracted answer does not become a new verdict.
The evaluator checks the actual `raw_reply` with the existing parser and original
checker. Cached parsed answers cannot replace malformed or missing raw text.
The original response remains available for inspection after checking.

These are offline checks of retained response text and declared identities.
They neither authenticate its provenance nor retroactively add a shared PFP
task/attempt/input binding to an old record. Use the existing shared turn path
for current Adversary model interactions and the original versioned replay readers
for historical custody. The old YAML schemas and files remain unchanged.

## Examiner quiz through the shared PFP turn

The [Examiner quiz runner](../../_lev_examiner_theoretical_minimum_quiz/z_solutions_and_verifiers/llm_quiz_runner.py)
retains its thirteen current layer specifications, original zero/few-shot
conversation, mock fixtures and independent quiz checks. Its live transport
delegates to the existing PFP/accounted boundary. The original wire answer is
carried inside the bound PFP answer; this envelope changes the outer protocol,
so historical bare-wire observations are not directly interchangeable.

Only a checked model answer reaches the original quiz evaluator. A network
failure, malformed envelope or wrong task binding is an operational refusal,
not a synthetic `<exception<...>>` answer and not a mathematical NONDESCENT
finding. Retain the actual reply and known/unknown accounting observations.
An uncertain send or bill stops later layers under the same allowance.
Neither a `:free` model suffix nor a private API key authorizes a fresh budget.

The [quiz usage instructions](../../_lev_examiner_theoretical_minimum_quiz/README.md)
show explicit model, call and financial selection with fresh output paths.
Temperature remains zero and the original output bound is 150 tokens; no
provider schema constraint or answer-bearing fixture is added to the request.
Explicit few-shot exemplars remain part of their original condition. Historical
JSON receipts are unchanged. A quiz PASS has only the scope of the existing
finite/template checker; it does not prove the scientific assertions suggested
by a layer name or demonstrate a general model advantage.

## Plain prompt facades and prepared turns

The older two-prompt `LlmGateway.complete(system, user)` facade now uses the
existing accounted PFP gateway. Its answer passes the shared task/attempt/input
check, while `LlmReply.raw_response` preserves the original decoded vendor
envelope. Supply the same gateway across callers to retain the continuing call
and cost allowance; a key or an extra facade instance cannot create new spend
authority. See the [Python composition](../../../../adversary/documentation/shared_teamwork.md#two-prompt-python-completion-facade).

Review the callable facade as well as the preferred backend when checking a
migration. The earlier backend migration did not cover this separate exported
API. Conversely, an already-prepared PFP task should retain its current adapter:
adding another envelope changes the task the original checker expects. Preserve
both the checked answer and original wire as distinct values. Existing historical
files remain unchanged, and this selected route repair does not close the full
sender inventory or establish a new model-performance result.

## Consistency teaching scene through PFP

The retained `naked_prompt_launder.py` scene used the deleted
`bench/head_to_head` directory. Its generator, direct/CoT prompts, verdict parser
and exact potential-propagation judge now live in the existing task-profile
estate at `workflows.wf12_mechanism_control_arms.pilots.consistency_teaching`.
They come from [the original source at bc42aa0](https://github.com/dbccpage/the_symbol_game/tree/bc42aa0a7156fcdf2122f0c8c43a52268e9eac84/bench/head_to_head).
Only the used judge is recovered: the historical exponential `phi1` minimizer
and its paper-path bootstrap remain historical. The graph construction, verdict
logic and original direct/CoT prompt text are retained.

For a zero-provider exercise, compare the original clean and poisoned instances:

```python
from workflows.wf12_mechanism_control_arms.pilots.consistency_teaching.tasks import generate_instance
from workflows.wf12_mechanism_control_arms.pilots.consistency_teaching.host import host_verdict

clean = generate_instance(n_items=3, n_relations=3, poisoned=False, seed=1)
poisoned = generate_instance(n_items=3, n_relations=3, poisoned=True, seed=1)
assert host_verdict(clean) == "CONSISTENT"
assert host_verdict(poisoned) == "CONTRADICTION"
```

This checks exact finite constraints. It does not measure what an LLM will say,
and a model can correctly identify the poisoned graph. A recorded wrong answer
is a finding about that response, not a general law of model behavior.

Current recording belongs to `pfp.infrastructure.consistency_teaching`.
Its `record_one(..., gateway=existing_gateway)` accepts the enclosing run's
accounted gateway. Use that same gateway for successive cases. Original public
arguments and the 2,048-token default remain; no key-only sender or implicit
`.env` loading is restored. Education delegates recording and owns video display.

From the repository root, select an explicit model and a new output directory:

```powershell
python pilots/education/track_a/scenes/naked_prompt_launder.py record --model YOUR_MODEL --output-dir NEW_DIRECTORY --max-provider-calls 2 --max-output-tokens 2048 --max-estimated-cost-microusd 500
```

The estimated allowance uses the existing gateway policy; it is not a hard
vendor billing guarantee. The two original cases are the direct three-cycle and
the eight-item/fourteen-relation CoT instance. The same gateway and ledger cover
both. Binding, malformed-response and accounting refusals retain their actual
evidence and stop the sequence. No refused reply becomes a host verdict or
silent retry. Existing capture paths are refused before dispatch.

Rendering is separate and makes no provider call. It requires the existing
Matplotlib/FFmpeg tools and a fresh MP4 path:

```powershell
python pilots/education/track_a/scenes/naked_prompt_launder.py render --input SAVED_CAPTURE.json --output NEW_CLIP.mp4
```

Historical `_render` JSON/MP4 files retain their bytes and old meaning. Rendering
one does not retroactively add a PFP binding or reissue the model observation.
The current route adds checked transport around the original prompts; comparisons
with historical naked-prompt observations must account for that changed envelope.
This repair does not reproduce the old benchmark or establish improvement.

## Interactive notebook completions

The teaching `SymbolGameLLMClient` now delegates live work to the existing PFP
task-turn contract and the enclosing run's accounted provider gateway. See the
[notebook composition examples](../../../education_app/frontend/notebook_lib/README.md).
Keep the same gateway for successive calls and clients; the notebook does not
create another allowance. OpenRouter credentials and local endpoint configuration
belong to that supplied gateway. Selecting a provider in a widget does not create
a transport or authorize a fresh budget.

Explicit `mode="mock"` keeps the original deterministic teaching outputs. A
missing key, failed request or invalid live reply no longer substitutes those
outputs. In particular, `LAND 0` from an offline fixture cannot stand in for a
failed live derivation. The actual answer must carry the prepared task, attempt
and input bindings; passing this check still leaves the mathematics unverified.
Original prompts, temperatures and the 512-token bound remain part of the
teaching experiment. The fence and fluff scores are instructional heuristics,
not a semantic proof checker or evidence of a general model advantage.

This applies the existing fixture-isolation rule at a real teaching boundary.
Review active notebook helpers alongside CLI facades: a mediated preferred
backend alone does not cover a separate direct HTTP client. Historical receipts,
notebooks and output files retain their bytes. The focused controls use synthetic
provider responses; no live provider/local run or full sender coverage is claimed.

## Contract specifications and execution verification

To inspect the current normal-form YAML specifications, use the existing audit:

```powershell
python -m pfp.entrypoints.cli.pfp_normal_forms audit-contracts
```

It checks the catalog against its declared standard. Zero findings means the
specifications satisfy that audit; it does not establish confluence, a completed
chase, zero candidate defects or any stage-transition invariant. The existing
`run-examples` command in the same module exercises selected relational examples.
Those finite results do not certify every registered normal form.

`python -m pfp.entrypoints.cli.pfp verify-contracts` and the
`VerifyPfpContractsUseCase` execution-verification methods cannot establish those
claims from metadata alone. They now return an explicit unavailable-verifier
refusal instead of constructing successful execution receipts. Missing or
malformed specifications retain their input errors. A pilot's expected outcome,
claimed evidence or existing status is not a check of its current execution;
calling this verifier leaves its original fields intact.

This fixes a reproduced false success: the previous CLI printed that 111
contracts across normal forms and stages were verified after only loading
normal-form metadata. Full verification remains open until actual candidate
inputs reach the appropriate existing checker and satisfy the original
obligations. Do not reinterpret a structural audit or a typed refusal as closure.
Historical YAML, scientific sources and receipts retain their bytes and meaning.

## Current Paper 008 graph benchmark

New runs use `pfp.infrastructure.retraction_benchmark` and its
`pfp.entrypoints.retraction_benchmark` command. The original
[Paper 008 runner](../../../../atlas/coda_atlas/F004_papers/015_pfp/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/code/retraction_benchmark_runner.py),
paper deposit and recorded results retain their bytes and historical behavior.
The current derivative retains the six graphs, integer potential/cycle checks,
prompt text and verdict parser. It replaces direct HTTP and the old float budget
with the existing PFP task turn and enclosing accounted gateway.

The four original conditions answer different questions:

| Condition | Participant input and interpretation |
| --- | --- |
| `baseline` | Graph and verdict request. No host answer is supplied. |
| `hinted` | Adds host residuals that determine the answer. This is assisted, answer-bearing input and cannot support a blind-reasoning claim. |
| `scratchpad` | Adds the original public propagation procedure. It does not supply the host's computed answer. |
| `exact_oracle` | Copies the host verdict as a zero-model control. It is not a model observation. |

For a small offline exercise with the original deterministic stub:

```powershell
python -m pfp.entrypoints.retraction_benchmark --conditions baseline hinted --tasks retract_01_tree_clean retract_03_triangle_poisoned --output-dir NEW_OFFLINE_DIRECTORY
```

The stub reads prompt text; it measures no LLM. In particular, its blind
poisoned-graph mistake and its success with answer-bearing hints demonstrate
the conditions and scoring, not model behavior or a general PFP advantage.

For a separately authorized live run, select the model and allowance explicitly:

```powershell
python -m pfp.entrypoints.retraction_benchmark --live --model YOUR_MODEL_ID --conditions baseline scratchpad --tasks retract_01_tree_clean --max-output-tokens 128 --max-provider-calls 2 --max-estimated-cost-microusd 1000 --output-dir NEW_LIVE_DIRECTORY
```

The original 128-token limit now includes the PFP envelope. A larger explicit
bound changes the experimental setting; report it when comparing runs. Provider
pricing and credentials come from the existing configured factory. The estimated
allowance is a reservation policy, not a provider-enforced maximum bill.
Python callers can pass the same accounted gateway as `client` to successive
`run_benchmark` calls or to `run_conditions`; one enclosing allowance covers
the selected cases and conditions. No new client or condition resets it.

The actual reply must pass PFP task/attempt/input checks before its verdict is
parsed, and its answer must remain text. The route preserves temperature zero
and does not add provider-side `response_format` decoding. The original exact
host still determines graph consistency. Malformed bindings, unknown cost and
ambiguous sends retain their observations and stop the live sequence. They
cannot become an offline answer, a zero-cost response or an automatic retry.
Reports retain the known subtotal and unknown-cost count even when the total
cannot be determined. A positively established refusal before dispatch adds
zero cost; a missing bill after an attempted send stays unknown. Replay checks
this distinction against the retained gateway observations. Existing output
directories refuse before dispatch.

Current captures retain raw wire, PFP checking and original host certificates.
Recheck them without credentials or provider calls:

```powershell
python -m pfp.entrypoints.retraction_benchmark --replay SAVED_CURRENT_DIRECTORY
```

Replay requires the current capture schema and matching source/prompt/reply
bindings. Historical v2 receipts keep their original reader and are never
silently upgraded. The native migration and full original empirical protocol
remain open; this route establishes practical execution and scoped checking.

The documented two-condition/two-task offline command produced four rows: three
matches and the expected baseline poisoned-graph miss. All four replayed with
zero provider calls and no observed models. Twenty-eight focused controls cover
the canonical route, original source equality, malformed and unknown-cost
replies, continuing allowance, pre-dispatch cost, output preservation and replay
tampering. These observations concern deterministic/synthetic execution, not a
paid model study.

## Finite signed-graph workbench

The existing `symbol-game search-gauge` and `symbol-game serve` routes use
`pfp.infrastructure.adapters.finite_gauge` for their checker.
The two current modules are byte-identical copies of the retained
[Paper 002 sign checker](../../../../atlas/coda_atlas/F004_papers/015_pfp/002_pfp_signed_presentations_and_search_frontier/code/genesis_alpha/sign_graph.py)
and [bounded search checker](../../../../atlas/coda_atlas/F004_papers/015_pfp/002_pfp_signed_presentations_and_search_frontier/code/genesis_alpha/frontier_search.py).
The paper deposit and its historical receipts remain unchanged. Current runs
load one canonical module pair, without the removed `research.*` namespaces or
a source-checkout fallback. The relative import preserves one set of current
witness types; historical classes are not aliases for current runtime types.

Run a small graph directly through the existing command:

```powershell
python -m pfp.entrypoints.cli.symbol_game search-gauge --fixture gauge_even_triangle --node-budget 8 --pace-ms 0
python -m pfp.entrypoints.cli.symbol_game search-gauge --fixture gauge_odd_triangle --node-budget 8 --pace-ms 0
python -m pfp.entrypoints.cli.symbol_game search-gauge --fixture gauge_odd_triangle --node-budget 3 --pace-ms 0
```

These exercise `GAUGE_VERIFIED`, `RESTRICTED_OBSTRUCTION` and budget-limited
`UNKNOWN`, respectively. The last JSONL event contains the independently
rechecked result. A partial search does not establish an obstruction. Use a new
`--output-dir` to retain the existing event and result files, or provide a typed
YAML packet with `--input-file pfp/fixtures/gauge_odd_triangle_input.yaml`.

With the existing optional `web` dependencies installed, the same implementation
drives the local workbench:

```powershell
python -m pfp.entrypoints.cli.symbol_game serve --port 8765
```

Open `http://127.0.0.1:8765`. The existing API and event stream retain their
behavior; the workbench's one-worker checker call and scheduling are unchanged.
This is a finite signed-graph control with no LLM or provider charge. It establishes
neither a physical Hamiltonian reduction nor a general sign-problem result.
The original checker versions, candidate ordering and receipt digests remain;
new snapshots bind the current packaged source bytes.

<!-- source: 21_prompt_template_contracts_and_single_prompt_standard.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Prompt Template Contracts, Containment Law & Single Prompt Standard ($P \\mapsto P^* \\to \\{p_i\\}$)"
kind: architectural-monograph
audience:
  - engineers
  - coding-agents
  - researchers
status: active
maturity: canonical
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp/infrastructure/yaml/prompts
  - pfp/infrastructure/yaml/prompts/schemas/template_schema_models.yaml
  - pfp/domain/prompt_representations
last_verified: 2026-10-20
verification_scope: module paths and symbol names checked against tracked source and Git history; YAML inventory listed; no test run
---

# 21. Prompt Template Contracts, Containment Law & Single Prompt Standard ($P \mapsto P^* \to \{p_i\}$)

For the finite-QM prompt template, staged workflow, execution mode and attached
LLM techniques, see the
[finite-QM reference workflow](../../../workflows/wf20_derivation_loop_with_lift_grants/pilots/finite_qm_prompt/stages_and_mode.md).
That candidate profile reuses the shared task-turn envelope; it does not rename
this page's packet contracts or the existing numbered stage machine.

**AuthorityEffect:** `None`  
**Governing Standard:** Containment Law, Template Integrity, External Verification Gateway  
**Document Status:** Adopted Canonical Specification & Architectural Monograph  
**Sibling Monograph:** [`06_prompt_packet_stage_synthesis.md`](06_prompt_packet_stage_synthesis.md)  
**Implementation Modules (historical; not present at the 2026-10-20 pin):**
- Builder `p_star_builder.py`, runtime `runtime.py`, expansion tree `tree.py`, adapters `adapters.py` and migration `migration.py`. The paths given here earlier, under `pfp/infrastructure/prompt_templates/` and `pfp/domain/prompt_templates/`, have no commit in Git history. Modules with these names lived under `education/pfp/python/` and were deleted on 2026-10-10 in commit `e6537cc3cf` ("Retire PFP detritus..."), together with `tests/test_p_star_builder.py`.
- Current code: a word search of tracked Python and Rust finds no definition of `build_p_star`, `expand_prompt`, `ExpansionReceipt`, `assert_cardinality_law`, `render_response_schema`, `active_prompt_nodes` or `UNRESOLVED_CHILD_PACKET`. `PromptPacketV0_1`, `SubpromptSlot` and the `expand_prompt` contract survive as YAML schema text in [template_schema_models.yaml](../../../../pfp/infrastructure/yaml/prompts/schemas/template_schema_models.yaml) and `template_schema_types.yaml`; `max_depth: 5` is in `template_schema_containment.yaml`.
- So this page specifies the containment law and its YAML contracts; at the pin no executable checker enforces the law. Sections 2 to 6, 9 and 10 below describe that retired implementation.
- Prompt Templates: [`../../../../pfp/infrastructure/yaml/prompts/templates/`](../../../../pfp/infrastructure/yaml/prompts/templates/)
- Schemas: [`../../../../pfp/infrastructure/yaml/prompts/schemas/`](../../../../pfp/infrastructure/yaml/prompts/schemas/)
- Representations: [`../../../../pfp/infrastructure/yaml/prompts/reprs/`](../../../../pfp/infrastructure/yaml/prompts/reprs/)

---

## 1. Executive Overview & Problem Statement

Prompt engineering across complex multi-stage pipelines frequently suffers from semantic drift, informal envelope representations, and ad-hoc generation tracking. In earlier iterations of the Proposal Fidelity Protocol (PFP) and Symbol Game repositories, prompt assets were fragmented across sequential markdown stages (such as the legacy 8-stage sequence in `9_archive/symgame_v0/1_foundational_run/`), unvalidated YAML envelopes, and isolated demo seeds.

These legacy formats exhibited several recurring failure modes:
1. **Metadata-as-Policy Drift:** Structural invariants (such as fixed glyph counts and policy stamps) were treated as descriptive metadata rather than schema-enforced constraints.
2. **Lineage Incoherence:** Parent-child relationships, decomposition containment, and repeated runtime executions were conflated into flat parent/child lists, obscuring crossover and ancestry.
3. **Prose vs. Machine Drift:** Discrepancies between human-readable instruction templates and machine-validated output JSON schemas allowed model outputs to diverge from parser expectations.
4. **Antibody Conflation:** Learned immune defenses and antibody strings were attached without repository admission records, independent threat evaluations, or custody tracking.

The **Single Prompt Standard** unifies prompt ingestion, decomposition, execution, and verification under a single architectural contract:

$$P \mapsto P^* \to \{p_i\}_{i=1}^k$$

1. An untrusted seed stimulus $P$ enters the protocol (from raw text, external stimulus, or a seed file).
2. The orchestrator constructs root prompt $P^*$ as an envelope conforming to `PromptPacketV0_1` (schema `2.0.0`, `authority_effect: None`).
3. Root prompt $P^*$ decomposes into an ordered list of subprompts $\{p_i\}_{i=1}^k$ forming a directed tree $T = (V, E)$.
4. **Generation Invariance:** Root prompt $P^*$ and all decomposed subprompts $p_i$ share the identical `generation_id` because they originate in the same co-generation decomposition event.
5. **Parent Lineage Invariant:** $P^*$ is declared as the first parent in each child $p_i$'s lineage (`parents[0].prompt_id == P*.prompt_id`, with `relationship == "decompose"`).
6. **Root Ancestry Invariant:** $P^*$ is registered in each child's `root_prompt_ids`.
7. **Containment Cardinality Law:** Total tree node count satisfies:
   $$\text{cardinality}(n) = 1 + \sum_{c \in \text{children}(n)} \text{cardinality}(c)$$

### Epistemic Demarcation: Prompt Packets vs. Host Packets

As established in [`06_prompt_packet_stage_synthesis.md`](06_prompt_packet_stage_synthesis.md), prompt packets (`PromptPacketV0_1`) are **envelopes around untrusted prompt text and instructions**. They are distinct objects from host packets:
- **Prompt Packet:** Carries task instructions, decomposition slots, system policies, and untrusted stimuli. Its generation carries `AuthorityEffect: None`.
- **Host Packet:** A cryptographic RFC 8785 canonical JSON envelope (`core.symbol-game.packet-envelope.v2`) submitted to sovereign Rust execution engines and verifiers.

---

## 2. Mathematical Contract & Formal Invariants

Let $P$ denote the untrusted input stimulus. The mapping $\mathcal{B}: P \mapsto (P^*, \{p_i\}, \mathcal{R}_T)$ operates under strict constraints:

### Invariant 1: Envelope Typing
$P^*$ and every child $p_i$ are valid instances of `PromptPacketV0_1` (schema `2.0.0`, `authority_effect: None`). Unknown root fields are rejected.

### Invariant 2: Lineage and Co-Generation Identity
For root $P^*$ and child subprompts $p_i \in \{p_1, \dots, p_k\}$:
- $P^*.\text{lineage}.\text{prompt\_id} = \text{ID}(P^*)$
- $P^*.\text{lineage}.\text{generation\_id} = g \in \mathbb{N}_0$
- $P^*.\text{lineage}.\text{mutation\_kind} = \text{"root\_seed"}$ (or prior lineage mutation kind if derived)
- For every child $p_i$:
  - $p_i.\text{lineage}.\text{generation\_id} = g$ (identical to $P^*$)
  - $p_i.\text{lineage}.\text{mutation\_kind} = \text{"decompose"}$
  - $p_i.\text{lineage}.\text{parents}[0] = \text{ParentPrompt}(\text{prompt\_id}=\text{ID}(P^*), \text{generation}=g, \text{relationship}=\text{"decompose"})$
  - $\text{ID}(P^*) \in p_i.\text{lineage}.\text{root\_prompt\_ids}$

### Invariant 3: Source Content Integrity
The root's incoming text is bound in $P^*.\text{source}$ with an exact SHA-256 digest (`sha256:...`). Each child $p_i$ binds its own localized slice or text in $p_i.\text{source}$ with a corresponding SHA-256 digest, while referencing the source field in $P^*$ via `source_field = "user_prompt.audit_elements.i"`.

### Invariant 4: Decomposition Slot Agreement
When $P^*$ declares subprompts ($k \ge 1$):
- $P^*.\text{decomposition}.\text{splitter} = \text{"declared"}$
- $P^*.\text{decomposition}.\text{subprompts}$ contains $k$ contiguous, zero-indexed `SubpromptSlot` entries.
- Ordinals satisfy $o_i = i$ for $i \in \{0, \dots, k-1\}$.
- When $k = 0$, $P^*.\text{decomposition} = \text{null}$, yielding a single leaf node ($|T| = 1$).

### Invariant 5: Cardinality Verification
Evaluation of `expand_prompt(P*, packets={p_i})` produces an `ExpansionReceipt` $\mathcal{R}_T$. The receipt satisfies:
$$\text{cardinality}(T) = 1 + \sum_{i=1}^k \text{cardinality}(p_i)$$
Any mismatch between declared node references and actual packet instances fails closed with `DERIVED_FIELD_MISMATCH` or `UNRESOLVED_CHILD_PACKET`.

---

## 3. The Containment Law & Expansion Tree Architecture

For a successfully validated expansion tree $T$:

$$\text{cardinality}(n) = 1 + \sum_{c \in \text{children}(n)} \text{cardinality}(c)$$

### Structural Rules

1. **Leaf Invariant:** $|T| > 1$ if and only if the root has nonempty declared `decomposition.subprompts`. Absent decomposition or `splitter: none` with an empty list yields one leaf ($|T| = 1$). A refusal is evaluated as a single leaf. Headings, questions, models, audit elements, sections, family members, antibodies, and runs do not create children automatically.
2. **Expansion Receipts without Execution:** `expand_prompt(packet, max_depth=5)` computes an `ExpansionReceipt`; it does not run prompts. Cardinality is absent from template seeds. A stored receipt with an incorrect count fails `assert_cardinality_law` with `DERIVED_FIELD_MISMATCH`. Every node carries `authority_effect: None`; the receipt carries `evidence_effect: None`.
3. **SubpromptSlot Contract:** A `SubpromptSlot` declares:
   - `slot_id`: Local string identifier.
   - `role`: Role string assigned to the subprompt execution.
   - `source_field`: Resolvable dotted path to the source field in the parent packet.
   - `ordinal`: Zero-based integer index. Ordinals must be ordered and contiguous ($0, 1, \dots, k-1$).
   - `packet_id`: Optional identifier for an existing child packet.
4. **Integrity and Cycle Defense:** A referenced child owns its own decomposition. Its original text must match the parent's declared source-field text. A cycle, unresolved child, depth breach (`depth > max_depth`), or node-budget breach produces an error, not an extra tree node. Reusing identical content in two distinct slots yields two occurrences; it does not invent two genome identities.
5. **Response and Antibody Slots:** Response sections require both `expands_to_subprompt: true` and a matching slot. Antibody insertions require an explicit slot with `role: antibody` to count as children. Family size and tree cardinality are completely independent metrics.

### Two-Stage Lifecycle: Candidate Computation vs. Agreement Adoption

Containment evaluation strictly separates proposal inspection from execution permissions:

```mermaid
graph TD
    A["Root Packet P*<br/>(declared decomposition)"] --> B["1. Compute Candidate Receipt<br/>expand_prompt(P*, packets)"]
    B --> C["ExpansionReceipt<br/>(authority_effect: None)"]
    C --> D{"Host Agreement Callback<br/>Verified against host records?"}
    D -- "No / Revoked / Stale" --> E["Adopt Root Only<br/>active_prompt_nodes = {P*}"]
    D -- "Verified Agreement" --> F["Adopt Full Tree<br/>active_prompt_nodes = {P*, p_1, ..., p_k}"]
    F --> G["Host Execution<br/>(Cargo / Rust Engine)"]
```

1. **Compute Candidate Receipt:** Explicit declarations suffice. This allows static linting, schema validation, and PR review of the expansion structure without executing any prompt.
2. **Adopt Child Prompts:** Populating `active_prompt_nodes` requires an external agreement reference verified by a host callback against the exact computed proposal and source. Without verified agreement, only the root $P^*$ is active. A stale, revoked, mismatched, or self-authored agreement fails closed. Agreement adopts the declared tree; execution remains strictly the domain of the host engine.

---

## 4. Architecture Refactor & Defect Remediation

During the unversioned prompt refactor (PR #1056), seven core failure modes in the legacy prompt stack were audited and remediated:

| Finding in Legacy Stack | Remediation in Single Prompt Standard |
|---|---|
| `slot: fixed` was treated as informational metadata. Changing `atomic_glyph_count` from 38 to 39 still passed the Python model. | Constants are strictly enforced by both the generated Python model and structural JSON Schema. Policy `SPK-001` content is preserved as a declared immutable constraint. |
| Python accepted an omitted `lineage`; the JSON Schema required the key. | Structural schemas are derived directly from the generated Python models, with declared cross-field constraints. Both validators are tested in parity. |
| A required, empty `seed_sections` list made an otherwise ordinary leaf node invalid. | The list is optional. Empty sections and audit lists are valid. Non-empty seed lists are rejected by explicit template-mode validation. |
| `"true\|false"` was used as a response placeholder string, causing type confusion with actual booleans. | Descriptors are preserved in the template; actual answers are strictly validated with `PromptResponse`, `render_response_schema`, and `validate_response`. |
| Single parent and child lists could not represent crossover, containment, and repeated execution coherently. | Mutation ancestry uses `parents` and `root_prompt_ids`; containment uses `decomposition`; executions use occurrence records. `decompose` is a distinct mutation kind. Family membership remains `family_name`. |
| Antibody text and an `active` label lacked repository admission, independent-danger, fixture, and custody tracking. | Candidates, insertion requests, and guard evidence are separated. Candidates cannot self-admit. Insertion requires an external host verification port. |
| Prose templates and hand-written output examples could drift over time. | Rendered `template_single_slot.yaml` is generated from the typed packet. It retains exactly one `[USER PROMPT]` slot. The response schema string embeds a machine schema for typed outputs. |

---

## 5. Repository Data Coverage & Subsystem Boundaries

The prompt standard carries data bindings across three major repository subsystems while enforcing clean architectural separation:

| Subsystem | Data Carried in Prompt Packets | Authoritative Subsystem Owner |
|---|---|---|
| **OEWAS** (Workflow & Autopoiesis) | Pinned workflow, catalog, and composition references; agents, skills, and anti-skills; operation snapshots; colored ports; schema and validator digests; lifecycle facets; ordered steps and dependencies; gate, mode, and numbered-stage references. | `OperationV3`, `PortSpecV3`, lifecycle value objects, and `domain/workflow_graph.py`. The prompt adapter projects the planar workflow declaration. OEWAS owns composition validation and catalog indexing. |
| **Prompt Civilization** | Immutable source references; multi-parent ancestry; declared domain; protected source spans; Wild birth tags; genome reference; custody view and ledger revision; domain placement; population, rank, fitness, cemetery, and genealogy references; separate execution occurrences. | `PromptGenomeV1`, `PromptViewV1`, `DomainPlacementV1`, `ExecutionOccurrenceV1`, and persistent ledgers. Views and ranking do not create or alter prompt identity. |
| **OEEIS** (Immune System) | Candidate pharmacy records; positive/negative fixtures; reproduction references; insertion requests; separate admission, detector hit, danger, activation, and custody references; self-panel, holdout, quarantine, retirement, and propagation references. | Pharmacy farm, admission, and guard-activation modules. A schema-valid reference does not constitute authenticated evidence, independent danger, admission, or execution permission. |

### Architectural Fences

1. **Python Role:** Python modules handle contracts, serialization, validation, tree calculation, and adapters. They do not implement mathematical solvers, immune gates, custody databases, or host execution engines.
2. **Budget Enforcement:** Token, call, and cost budgets recorded in prompt envelopes are specifications. Presence in YAML does not make it an enforced budget; sovereign host runtimes enforce limits across all children and retries.
3. **Artifact Integrity:** `ArtifactRef` pins an artifact ID, schema reference, and SHA-256 digest. URIs are informational and never fetched during contract evaluation. Unknown root fields fail validation.

---

## 6. Verification Findings & Corrections to Grok

The regression suite exercises constants, empty leaves, boolean responses, declared trees, source digests, migration, host agreement, and insertion boundaries.

| Test Case | Computed Cardinality | Structural Rationale |
|---|---|---|
| Retrieved `seed_prompt.md`, no declaration | 1 | Single leaf node; `decomposition: null` |
| Retrieved golden `prompt.yaml`, no declaration | 1 | Single leaf node; `decomposition: null` |
| Synthetic section declaration with 3 children | 4 | $1 + 3 = 4$ |
| Synthetic root $\to$ child $\to$ grandchild | 3 | $1 + 1 + 1 = 3$ |
| 3 sections, with 12 element children under elements section | 16 | $1 + 3 + 12 = 16$ |

### Pinned Golden Fixture Correction
Historical Grok evaluation suggested a cardinality of 18 for the nested golden prompt. Analysis of the pinned golden `prompt.yaml` confirms it declares **12** audit elements ($E_0 \dots E_{11}$). Under three sections, the exact cardinality is:

$$\text{cardinality}(T) = 1 + 3 + 12 = 16$$

Worked recursion. Call the three sections $s_1, s_2, s_3$ and put the twelve element children under $s_2$. Each element is a leaf, so cardinality$(E_j) = 1$. Then cardinality$(s_2) = 1 + 12 \cdot 1 = 13$, cardinality$(s_1) = $ cardinality$(s_3) = 1$, and the root gives $1 + (1 + 13 + 1) = 16$. Each node is counted once, at the level where it is declared. The builder example in section 9 is the same law with one level: $1 + 8 \cdot 1 = 9$ nodes, of which 8 are leaves.

Eighteen would require 14 element children or two additional explicitly declared nodes. No split was applied to the repository fixtures.

### Policy and Telemetry Demarcation
Golden `prompt_result_001.md` stamps `derived_under_policy: SPK-002` beside `packet_id: SPK-001`. A confidence field, where present, requires a separate telemetry scope. Demo 001's round-1 result parses as YAML under `SPK-001`. The linter reports failure without silently repairing documents. Confidence checks are scoped hygiene heuristics, not general semantic detectors. Lean fragments in golden prompts remain explicitly F0 syntactic sketches; no Lean theorem verification is performed by prompt adapters.

---

## 7. Policy Manifest, System Prompt Fences & Response Schema

Every generated $P^*$ root envelope embeds the immutable `SystemPrompt` containing:

### 1. Semantic Policy Manifest (`SPK-001`)
- **Policy ID:** `SPK-001`
- **Mandatory Response Stamp:** `derived_under_policy: SPK-001` in all model responses.

### 2. MSS-0 Grammar Constraint
- **System Name:** `SYM SYS`
- **Atomic Glyph Count:** 38 (labels $a..z$, numeric $0..9$, delimiters $\langle$, $\rangle$).
- $\langle\rangle$ is explicitly a 2-glyph pair, not an additional atomic glyph.
- Numeric labels require explicit semantic licenses for arithmetic or weight interpretations.

### 3. Operator Semantics (Layer 1)
- Syntactic binary operators only.
- Forbidden unlicensed interpretations: arithmetic, multiplication, tensor product, boundary, coboundary, causality, optimization, physical transition.

### 4. MSS-0 Topological Typing Hierarchy
- **Level 1:** $N$ (Node / 0-simplex)
- **Level 2:** $L$ (Edge / 1-simplex)
- **Level 3:** $C_2$ (Cycle / 1-chain closed loop; strictly distinct from filled region)
- **Level 4:** $F_1$ (Face / 2-simplex / triangle; strictly requires declared 2-cell)
- **Level 5:** $M_1$ (Mass / topological lock; requires LockStructure, ObstructionClass, ConstraintInvariant)
- **Level 6:** $H_1$ (SelfModel / recursive locus)

### 5. Evaluator Scope Rule
Evaluator receipts promote only the claim type directly tested:
- `cargo test`: Promotes implementation behavior; does not promote mathematical truth.
- `SymPy`: Promotes symbolic calculation; does not promote empirical reality.
- `Lean 4`: Promotes formal theorem validity relative to stated axioms; does not promote physical claims.
- Confidence scores: Promote nothing.

### 6. Claim Hygiene Discipline
- **Forbidden vocabulary:** Adheres to the barred promotional terms cataloged in `RULE[user_global]` (e.g., claims of unconditioned proof, universality, or infallibility without bounded formal proof receipts).
- **Default posture:** Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems.


### 7. Machine Response Schema (`PromptResponse`)
Model responses to $P^*$ or any $p_i$ must conform strictly to `PromptResponse`:

```yaml
derived_under_policy: SPK-001
summary:
  narrowest_defensible_thesis: "<Single narrow defensible thesis statement>"
  evidence_scope: "<Exact evidence scope, model, and evaluator bounds>"
  next_concrete_test: "<Specific falsifiable test to execute next>"
sections: []
process_integrity:
  seed_allows_theory_refutation: true
  detected_prompt_biases: []
  should_continue: true
```

Responses failing this schema were rejected by `validate_response()` in the retired `runtime.py` (historical; see the module note at the top).

---

## 8. Canonical Unversioned Template Inventory

Following PR #1056 and PR #1058, all prompt YAML assets adhere to the unversioned naming rule `template_<slug>.yaml` with $\text{len}(\text{slug}) \le 20$. Version history is maintained in Git rather than on-disk version directories.

### 8.1 Runtime Templates (`pfp/infrastructure/yaml/prompts/templates/`)

| File | Slug (Length) | Contract Role & Scope |
|---|---|---|
| `template_operad_compressed.yaml` | `operad_compressed` (17) | 3-Layer compact operad prompt template (Environment, TreeSkeleton, SpanTable). |
| `template_operad_categorical.yaml` | `operad_categorical` (18) | Category-theoretic multicategory operad prompt template (colours, operators, operands, grafting, ideals, annihilators). |
| `template_p_star_family.yaml` | `p_star_family` (13) | Compiled $P^*$ root prompt family template envelope (`mutation_kind: root_seed`). |
| `template_p_subprompt_family.yaml` | `p_subprompt_family` (18) | Compiled $p_i^*$ child subprompt family template envelope (`mutation_kind: decompose`). |
| `template_single_slot.yaml` | `single_slot` (11) | Runtime single-slot template with one `[USER PROMPT]` placeholder and response schema. |
| `template_typed_contract.yaml` | `typed_contract` (14) | Authoritative typed contract carrying containment, slot metadata, and lineage. |
| `template_standard_base.yaml` | `standard_base` (13) | Base interface template defining `SPK-001` manifest and MSS-0 grammar rules. |
| `template_pfp_t0001.yaml` | `pfp_t0001` (9) | Stage 1 Single-Shot prompt role template (`PFP-T0001`). |
| `template_pfp_t0002.yaml` | `pfp_t0002` (9) | Stage 2 Public Workpad prompt role template (`PFP-T0002`). |
| `template_pfp_t0003.yaml` | `pfp_t0003` (9) | Stage 3 Final-From-Workpad prompt role template (`PFP-T0003`). |
| `template_pfp_r0001.yaml` | `pfp_r0001` (9) | Recipe configuration template (`PFP-R0001`). |
| `template_role_registry.yaml` | `role_registry` (13) | Canonical role registry mapping prompt roles, recipes, and cryptographic bindings. |

### 8.2 Formal Schemas (`pfp/infrastructure/yaml/prompts/schemas/`)

| File | Slug (Length) | Contract Role & Scope |
|---|---|---|
| `template_schema_prompt.yaml` | `schema_prompt` (13) | Raw prompt text schema and SHA-256 fingerprint envelope. |
| `template_schema_containment.yaml` | `schema_containment` (18) | Typed contract for prompt containment law and expansion limits (`max_depth = 5`). |
| `template_schema_models.yaml` | `schema_models` (13) | Formal schema specifications for prompt templates and expansion nodes. |
| `template_schema_types.yaml` | `schema_types` (12) | Shared type primitives for prompt roles, splitters, and mutation kinds. |

### 8.3 Representation Forms (`pfp/infrastructure/yaml/prompts/reprs/`)

| File | Slug (Length) | Representation Paradigm |
|---|---|---|
| `template_repr_raw.yaml` | `repr_raw` (8) | Raw verbatim prompt representation format. |
| `template_repr_structured.yaml` | `repr_structured` (15) | Structured prompt representation format with explicit sections. |
| `template_repr_relational.yaml` | `repr_relational` (15) | Relational prompt representation format with typed entities and relations. |
| `template_repr_symbolic.yaml` | `repr_symbolic` (13) | First-order symbolic expression format. |
| `template_repr_operadic.yaml` | `repr_operadic` (13) | 3-Layer compact operad prompt representation. |
| `template_repr_egraph.yaml` | `repr_egraph` (11) | Equational saturation e-graph normal form representation. |
| `template_repr_diagram.yaml` | `repr_diagram` (12) | Monoidal category planar string diagram representation. |
| `template_repr_cochain.yaml` | `repr_cochain` (12) | Simplicial complex and discrete differential form representation. |

---

## 9. Python Builder Implementation & CLI Workflows

### Python Builder Usage (historical)

The builder was implemented in `p_star_builder.py` (retired 2026-10-10, commit `e6537cc3cf`; the import path below does not resolve at the 2026-10-20 pin):

```python
from pfp.infrastructure.prompt_templates import SubpromptSpec, build_p_star

# 1. Define untrusted input seed P
seed_text = "Audit the 8 foundational derivation steps of SymSys."

# 2. Define decomposed subprompts {p_i}
subprompts = [
    SubpromptSpec(
        subprompt_id=f"P_STAR_STAGE_{i}",
        role="stage_auditor",
        text=f"Audit stage {i} derivation rules.",
        ordinal=i - 1,
    )
    for i in range(1, 9)
]

# 3. Construct P* tree
p_star, child_packets, receipt = build_p_star(
    seed_text=seed_text,
    prompt_id="P_STAR_FOUNDATIONAL_RUN",
    family_name="symgame_foundational_family",
    generation_id=0,
    author="pfp-orchestrator",
    subprompts=subprompts,
)

# Receipt certifies the containment law: |T| = 1 + 8 = 9
assert receipt.cardinality == 9
assert receipt.leaf_count == 8
```

### Operational CLI Commands (historical)

These commands do not run at the 2026-10-20 pin; the modules are retired. They are kept as a record of the earlier interface:

```bash
# Validate template typing against generated schema
python -m pfp.infrastructure.prompt_templates.runtime validate-template template_typed_contract.yaml

# Evaluate expansion tree and verify containment cardinality
python -m pfp.infrastructure.prompt_templates.runtime expand examples/declared_sections.yaml

# Evaluate expansion tree with child packets
python -m pfp.infrastructure.prompt_templates.runtime expand examples/nested_root.yaml --packets examples/child_packets.yaml

# Migrate legacy template while preserving origin hashes
python -m pfp.infrastructure.prompt_templates.migration legacy_template.yaml migrated.yaml \
    --prompt-file seed.txt \
    --prompt-id declared-packet-id \
    --author Orchestrator \
    --created-at-utc 2026-10-15T12:00:00Z
```

Do not clear an unresolved migration item solely to make a test pass. Resolve items against preserved originals and authenticated host records.

---

## 10. Claim Hygiene Summary

In strict accordance with repository Claim Hygiene directives:

1. **What this standard supports:**
   - Deterministic construction of root prompt $P^*$ and child subprompt trees $\{p_i\}$ from an arbitrary seed text $P$.
   - Strict co-generation lineage tracking with identical `generation_id` across the tree and $P^*$ as the first parent in each child's lineage.
   - Enforced containment cardinality law verification via `expand_prompt` and `assert_cardinality_law`.
   - Structural schema validation via `PromptPacketV0_1` and `PromptResponse`.
   - Unversioned on-disk template layout with standardized `template_<slug>.yaml` naming ($\text{len}(\text{slug}) \le 20$).
2. **What this standard does NOT support:**
   - It does not show that generative model outputs are mathematically correct or free of semantic bias.
   - It does not grant execution authority (`AuthorityEffect: None`).
   - It does not replace host agreement verification or external proof checkers (such as Lean 4).
   - Envelopes appearing in YAML do not constitute an enforced token/compute budget without host runtime throttling.
3. **Narrowest defensible claim:**
   - (Historical, before 2026-10-10.) The `p_star_builder` and runtime implementation constructed prompt trees conforming to the declared `PromptPacketV0_1` schema, link decomposition lineage to $P^*$, and satisfy the containment cardinality law for evaluated trees.
4. **Next test needed:**
   - Connect `build_p_star` with live OpenRouter runners in `pfp/infrastructure/pilot_runner.py` to evaluate model response compliance under `SPK-001` across multi-stage decompositions.

<!-- source: 23_finite_qm_workflow_walkthrough.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Finite-QM workflow walkthrough: from a public task to a checked certificate"
kind: instructional-walkthrough
audience: [beginners, researchers, engineers]
status: active
maturity: instructional
claim_status: scoped
authority_effect: "None"
source_revision: 305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d
source_paths:
  - pfp/entrypoints/cli/finite_qm_prompt.py
  - pfp/infrastructure/finite_qm_prompt.py
  - pfp/infrastructure/finite_qm_cochain_judge.py
last_verified: 2026-10-22
verification_scope: stage names and work-unit pins rechecked with hashlib against committed blobs at 305b9690; the displayed prepare output was not re-run; native judging and providers not run
---

# A finite task, a proposed answer, and an independent check

AuthorityEffect: None.

By the end, you should be able to prepare the actual finite-QM prompt, explain what its binding protects, and distinguish a valid response shape from a valid mathematical witness. You will also know what a repair request may reveal and what remains open after this example.

Allow roughly 30–45 minutes for reading and pencil work. This is a suggested study budget, not a measured completion time. You need signed arithmetic, basic JSON, and Python 3.12 with repository dependencies installed. The [certificate lesson](../levels/level_finite_qm_certificate_walkthrough.md) introduces the matrix notation as it is used.

Beginner route: follow this page in order, stop at each check, then complete the linked lesson's transfer exercise before reading its answer discussion. Expert route: inspect the source links and response schema first, then examine the task-binding, dual-feasibility and scope conditions below.

## 1. Name the actual mathematical job

The [public input](../../../../pfp/fixtures/finite_qm_workflow/c4_public_input.json) supplies a square-shaped graph with four oriented edges and one declared face. Each edge carries an exact number: `(2, -3, 5, 7)`. The task asks how much disagreement remains after subtracting differences of vertex potentials. A potential assigns one number to each vertex. An independent dual witness supplies a lower bound on every such repair.

This is a finite cochain precursor in a finite-QM research workflow. It does not derive physical quantum mechanics. The [work unit](../../../../pfp/fixtures/finite_qm_workflow/c4_work_unit.json) leaves scalar-field selection, a Hilbert carrier, positivity, Born pairing, tensor structure and unitary dynamics as unpaid imports. Lean and paper anchors are explicitly unbound for this task.

**Check:** Would the label `finite_qm` make this a derivation of the Born rule? No. The checker evaluates the supplied finite complex and the submitted certificate. A physical bridge needs its own assumptions, statement and evidence.

## One sum before the certificate

An **edge value** is one number on a directed edge of the supplied graph. The public input stores four edge values, in order: 2, −3, 5, and 7. A **face sum** adds the first three and subtracts the fourth, because the declared face coefficient on the fourth edge is −1.

Do that sum before any general claim about stages. 2 + (−3) = −1. −1 + 5 = 4. 4 − 7 = −3. The absolute value of −3 is 3. That 3 is the size of this face sum. It is not yet a checked certificate. A certificate also needs a potential, a dual witness, and a fresh binding.

**Check.** A reply prints `phi1 = 0` because the workflow is named finite QM. That reply fails. The face sum of this input is −3, so its size is 3, and a printed zero still has to survive the checker.

### Spoken segment

About 40 seconds. One idea: the face sum of this input has size 3. No screen is required.

"The four edge numbers are two, negative three, five, and seven. Add the first three and subtract seven. Two plus negative three is negative one. Negative one plus five is four. Four minus seven is negative three. The size of negative three is three. If a reply prints zero only because the label says finite QM, the check fails."

### Video beats

Worked example: the face sum of (2, −3, 5, 7). Narration matches the spoken segment. Say "negative" rather than a minus glyph.

| Time | On screen | Narration |
| --- | --- | --- |
| 00:00 | 2, -3, 5, 7 | The four edge numbers are two, negative three, five, and seven. |
| 00:08 | 2 + -3 = -1 | Two plus negative three is negative one. |
| 00:16 | -1 + 5 = 4 | Negative one plus five is four. |
| 00:24 | 4 - 7 = -3 | Four minus seven is negative three. |
| 00:32 | size 3 | The size of negative three is three. If a reply prints zero only because the label says finite QM, the check fails. |

## 2. Find the three controlling documents

| Asset | Read it to answer |
| --- | --- |
| [prompt_template.yaml](../../../../pfp/infrastructure/yaml/prompts/finite_qm/prompt_template.yaml) | What do the system and user prompts ask the proposer to construct? |
| [workflow.yaml](../../../../pfp/infrastructure/yaml/prompts/finite_qm/workflow.yaml) | What work, evidence and transitions belong to P0 through P5? |
| [mode.yaml](../../../../pfp/infrastructure/yaml/prompts/finite_qm/mode.yaml) | Which techniques, bounds and provider policy apply? |

The six research stages are P0 mine, P1 derive, P2 verify, P3 repair when needed, P4 challenge and P5 record. They are distinct from the eleven numbered public runtime stages and the 101 numbered teaching specifications in the [levels catalogue](../levels/README.md).

P0 fills four missions: M1 specifies the carrier and sources; M2 specifies admissible operations; M3 supplies relations and negative controls; M4 states certificate equations and evidence anchors. These are the prerequisites of a derivation, not an answer key. The supplied work unit already fills them for this one task.

The focused CLI prepares P1 derivation and P3 repair turns and can check a submitted certificate through the registered judge. P0, P4 and P5 include research instructions. These assets do not provide a new automatic six-stage live research runner.

## 3. Prepare one offline request

From the repository root, run this complete command:

```powershell
py -3.12 -m pfp.entrypoints.cli.finite_qm_prompt prepare pfp/fixtures/finite_qm_workflow/c4_work_unit.json --source-root . --attempt docs-walkthrough-1 --stage P1_DERIVE
```

This command was executed for this documentation review under Python 3.12.10 with exit status 0. Its relevant output was:

```json
{
  "status": "PROMPT_PREPARED",
  "provider_calls": 0,
  "checker_status": "NOT_RUN",
  "binding": {
    "attempt_id": "docs-walkthrough-1",
    "checker_id": "finite-qm-native-cochain-v1",
    "input_sha256": "b4cb292b27d010687ea1f7c4f5abef54da285a2b6bba0ae1c57793ec1c832c04",
    "task_id": "FQM-PRECURSOR-C4-CERTIFICATE-001"
  }
}
```

The full output also contains `system`, `user` and `response_schema`. The excerpt above is a preparation observation, not a certificate-checking receipt. No provider or native checker ran in this preparation. Later source edits may change the binding; always copy values from your own preparation.

Source check (2026-10-22, pin `305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d`). The work unit's pins were hashed with `hashlib` against `git show HEAD:path`, not against the dirty worktree. The public input pin `bacfa8ca0bcf63778acf28f60ecb84985b20b7332d38eebb7212d9008b08246c` matches the committed file. The `cochain.rs` pin `298c3b6de889046e380055e8c57807c0a98027a3d5a38f526957f53113b9acc4` matches the committed file. The earlier figure `b875f6ae...` is historical. The `input_sha256` `b4cb292b...` above is the 2026-10-18 preparation output. That command was not re-run on 2026-10-22, so copy the binding from your own preparation. An uncommitted edit of `cochain.rs` in this worktree hashed to `e124a0e5faebb06e8f6f5e7bc50af8aa1f5026ff902f0824f0f586c345c50ffc` and would fail the pin check. The judge adapter still imports `evaluate_prompt_cochain_disposition`.

The CLI checks the work unit's declared source pins against file bytes below `--source-root`. In this fixture they name the public input and native cochain source. Missing bytes, an escape outside that root or a digest mismatch stop preparation. Matching those two pins does not certify every dependency or re-run the checker.

**Prediction check:** If you change the input file but leave its pin unchanged, should preparation silently proceed? No. Inspect and explain the change; do not replace a pin only to turn a refusal into success.

## 4. Read the binding before constructing a reply

The response schema requires exactly `task_id`, `attempt_id`, `input_sha256` and `answer`. Copy the first three values from the prepared schema. `checker_id` belongs to the binding metadata; it is not an extra response field.

The [shared task-turn owner](../../../../pfp/infrastructure/task_turn.py) binds the prepared task and expected attempt. The finite-QM compiler places the stage instruction and original mission slots in that task and includes the system prompt's SHA-256 in its context. Thus the input hash is not just a hash of the four edge numbers.

The schema inside `answer` requires four entries: `potential`, `dual_witness`, `phi1` and `gamma2`. Both vectors have four rational coordinates. Each rational has exactly integer `num` and positive integer `den`, in reduced form. Use `{"num":3,"den":1}`, not `3.0`, `"3"`, or a nonreduced `6/2` pair. A correctly shaped rational can still be mathematically wrong.

Keep the original response bytes. Reformatting a response before checking changes the artifact being assessed. For the worked mathematical answer, use the [separate certificate lesson](../levels/level_finite_qm_certificate_walkthrough.md); attempt its arithmetic first.

## 5. Understand independent checking

After saving a complete schema-conforming response as `reply.json`, the checking command is:

```powershell
py -3.12 -m pfp.entrypoints.cli.finite_qm_prompt check pfp/fixtures/finite_qm_workflow/c4_work_unit.json reply.json --source-root . --attempt docs-walkthrough-1 --stage P1_DERIVE
```

This is an instruction for a later checking step, not a command executed by this documentation review. It requires an existing discoverable native host; an externally located host can be selected through the existing `CORE_SYMBOL_GAME_HOST` setting. Use the [runtime ownership guide](17_runtime_ownership_and_replay.md) for that environment. An unavailable host is an infrastructure limitation, not a false mathematical certificate and not an accepted result.

The [native judge adapter](../../../../pfp/infrastructure/finite_qm_cochain_judge.py) parses the supplied rational witnesses and calls the existing cochain evaluator. It checks the submitted candidate against the problem; it does not establish validity by comparing it with a stored answer. The required equations are:

```text
d1*d0 = 0
r = c - d0*a
d0^T*w = 0
max(abs(w)) <= 1
phi1 = norm1(r) = dot(w,c)
gamma2 = norm1(d1*c)
```

Here `c` is the public edge data, `a` the proposed vertex potential, `r` its remaining edge residual and `w` the proposed dual. The certificate lesson explains why feasibility plus equal lower and upper bounds establish the optimum for this problem.

**Check:** Does equality of two printed objective numbers suffice? No. The dual must also satisfy conservation and its norm bound, and the residual must be recomputed from the original input.

## 6. Repair from a bounded diagnosis

If the checking process identifies an appropriate repairable witness failure, a fresh request can be prepared with the original work unit and a new attempt:

```powershell
py -3.12 -m pfp.entrypoints.cli.finite_qm_prompt prepare pfp/fixtures/finite_qm_workflow/c4_work_unit.json --source-root . --attempt docs-walkthrough-2 --stage P3_REPAIR --failure-code G3_WITNESS
```

Do not treat this example failure code as an observed failure of the worked certificate. The workflow defines fixed guidance for schema, cochain, witness, countermodel and scope failures. It does not accept arbitrary feedback text that could leak an expected answer. P3 requires a failure code and a complete replacement certificate; it does not ask for a patch to the old response.

Use the new preparation's binding in the replacement. Check it with the same P3 and failure-code arguments:

```powershell
py -3.12 -m pfp.entrypoints.cli.finite_qm_prompt check pfp/fixtures/finite_qm_workflow/c4_work_unit.json reply_repaired.json --source-root . --attempt docs-walkthrough-2 --stage P3_REPAIR --failure-code G3_WITNESS
```

Stage and guidance change the task identity. Reusing the P1 input hash in a P3 response is an identity failure even when its arithmetic happens to be correct. The mode allows two candidate attempts. The manual workflow must preserve that bound; repeatedly invoking an offline preparation command is not an automatic budget controller.

## 7. Explain failures precisely

| Observation | Meaning | Learner's next action |
| --- | --- | --- |
| `PROMPT_PREPARED`, `NOT_RUN` | A bound request exists; no mathematical verdict exists. | Derive and submit a certificate. |
| Source digest mismatch | Declared source bytes do not match. | Resolve provenance before deriving against those pins. |
| Binding or schema failure | The response does not belong to this exact turn or shape. | Inspect the current response schema and identifiers. |
| Witness failure | A required mathematical predicate failed. | Recompute feasibility and objectives using permitted guidance. |
| Missing checker/infrastructure error | The required evaluation could not be completed. | Restore the declared checking environment; retain the failure. |
| Host acceptance | The supplied certificate meets the implemented checks on this bound task. | Challenge a fragile step and record the scoped result. |

## 8. Transfer and record

Complete the [changed-chord exercise](../levels/level_finite_qm_certificate_walkthrough.md#transfer-exercise) without consulting its answer discussion. Then explain why shifting every vertex potential by the same constant changes neither the residual nor the optimum. Finally, write the following four statements in your own words: what was supported, what was not supported, the narrowest defensible claim, and the next required test.

For this review: offline preparation and the displayed exact finite arithmetic are supported. Native judging, live efficacy, general quantum foundations and the full six-stage research execution were not exercised. The next checking step is replay of a retained submitted certificate through the required native owner, with a valid control and a genuinely invalid witness. That step needs its own observed result.

<!-- source: pfp_pciv_eis_llms_deep_research_prompt.md -->

# PFP, PCIV, EIS and LLMs - Deep Research Prompt

**Subtitle:** Discrete Algebraic Epistemology, Cochain Verification, and Lamarckian Immune Architecture for Frontier LLM Reasoning

---

> **Research status (2026-10-08):** The initial prompt and five model outputs below are archived pass-one material, not verified results or implementation authority.
>
> **Snapshot note (2026-10-20, source pin `c419cc6beb`):** The prompt and the five model outputs (Cerebras, DeepSeek V4, GLM 5.3, ChatGPT Pro, SciSpace) are kept verbatim as external text. Their vocabulary, figures, references and repository paths are quoted, not adopted, and were not revalidated in this pass. Strand names in them are pre-renumbering: `000_pre_genesis` is now [`000_oepregen`](../../000_oepregen/README.md), `001_genesis` is [`001_oegen`](../../001_oegen/README.md), `002_s_n` is [`002_oesn`](../../002_oesn/README.md), `003_minimal_symbol_system_n_mssn` is [`003_oemssn`](../../003_oemssn/README.md), `030_the_symbol_game_proposal_fidelity_protocol_pfp` is this strand (`004_oepfp`), and the prompt-civilization strand is [`010_oepciv`](../../010_oepciv/README.md). Only the final section, [Pass-one review and second-pass research prompt](#pass-one-review-and-second-pass-research-prompt), is maintained text; its links were repointed to current homes on 2026-10-20.

See [Pass-one review and second-pass research prompt](#pass-one-review-and-second-pass-research-prompt) at the end for the corrected research brief.

## PROMPT

> **Instructions for the Executing Model (ChatGPT Deep Research / GLM-5.3):**
> You are tasked with conducting an exhaustive, multi-disciplinary research investigation into how discrete algebraic structures, cochain obstruction verification, external authority firewalls, and evolutionary immune systems can be applied to overcome reasoning failure modes in Large Language Models (LLMs).
>
> Ground your analysis strictly in formal mathematics, theoretical computer science, compiler/formal-methods design, and empirical machine learning literature. Adhere to strict claim discipline: distinguish toy setting demonstrations from general theorems, avoid promotional hype, explicitly analyze failure modes and computational overhead, and frame all hypotheses with declared assumptions.

---

### I. Foundational Background & Theoretical Substrate

Modern LLM reasoning architectures predominantly rely on autoregressive token generation augmented by heuristics: Chain-of-Thought (CoT), Tree-of-Thought (ToT), Monte Carlo Tree Search (MCTS), Process Reward Models (PRMs), and prompt-level self-refinement (e.g., Reflexion, DSPy). While empirically effective on standard benchmarks, these approaches exhibit persistent structural failure modes:
1. **Unearned Consensus & Sycophancy:** Autoregressive self-evaluation allows models to hallucinate correctness or rationalize erroneous derivation steps without external ground truth.
2. **Cascading State Loss & One-Turn Auditor Failure:** In multi-turn reasoning traces, intermediate states and initial task constraints degrade; local one-turn step auditors lack the temporal-topological context to detect subtle state divergence.
3. **Absence of Conservation Laws & Invariants:** Free-form natural language CoT lacks discrete boundary conditions, conservation laws, and invariant certificates.
4. **Epistemic Catastrophic Forgetting & Prompt Bloat:** Multi-agent reasoning swarms either accumulate unmanageable prompt contexts across iterations or fail to structurally retain negative counterexamples (learned antibodies) from previous reasoning failures.

A mathematical and architectural framework addressing these limitations is codified in the **Symbol Game and Minimal Symbol System (MSS)** curriculum across six progressive estates:

1. **Pre-Genesis (`000_pre_genesis`):**
   - *Core Principle:* "Constrain epistemology, not mathematics."
   - Investigates the bare minimal response to an empty mark `<>`. With zero declared observations, distinct inscriptions are observationally equivalent. Task-forced distinctions require new observations without pre-judging their specific realization.
   - *One-Turn Auditor Insufficiency Theorem:* An evaluator observing only a single turn $(t \to t+1)$ cannot reliably certify correctness or detect state loss. Reasoning integrity necessitates an untrusted candidate model with full-history replay verification.

2. **Genesis Primitives & Relational Substrate (`001_genesis` / 19L57G1):**
   - 19 foundational relational categories establishing minimal finite admission from primordial void `<>` to Boson/Fermion exchange parity.
   - Metatheoretic regime state representation: $R = (D, F, I, U, Q)$ where $D$ is data, $F$ is judgment-form arities, $I$ is instances/tuples, $U$ is unresolved demands, and $Q$ is quotients/separations.
   - Minimal candidate response metrics ($\mu_1, \mu_2$), observational context collapse $\mathrm{Prof}_R(d)$, and structural isomorphism quotients $R_1 \cong R_2$.
   - **The Two Boxed Laws:**
     $$\boxed{S(n+1) \text{ may contain only structure forced by an unresolved Genesis obstruction at } S(n).}$$
     $$\boxed{\text{A mathematical realization } R(S(n)) \text{ has no authority to extend } S(n).}$$
     The representation arrow $S(n) \xrightarrow{\rho} R(S(n))$ is strictly one-way; embedding space or shadow mathematical models possess zero authority to extend the core derivation state.

3. **Discrete Presentation Tower & Survivor Dynamics (`002_s_n`):**
   - Irreflexive cut presentation with endpoint support $\Delta_{\mathrm{support}}(a,b) = |\{a, b\}| = 2$.
   - Separation of active obstruction registers ($W_n^{\mathrm{active}}$) from cumulative deduplicated receipt history ($H_n$).
   - Tower dynamics: Section lift $u_N$, typed retraction $\widehat{r}_N(u_N(x)) = \mathrm{inl}(x)$, and explicit typed non-descent (`NON_DESCENT`).
   - Discrete 4D Bianchi identities, alternation monitors, and holonomy cycle detection to halt non-terminating reasoning loops.

4. **Minimal Symbol System Tower (`003_minimal_symbol_system_n_mssn`):**
   - Tripartite ontological separation: **Genesis $S(n)$** (blind derivation stage) $\neq$ **MSS-N** (external finite specification atlas) $\neq$ **Symbol Game** (host/proposer evaluation protocol).
   - The Ascent Triad: $\text{declared successor} \neq \text{candidate lift} \neq \text{licensed lift}$. An atlas row is an obligation, not an execution receipt.
   - Repair-before-ascent protocol via discrete cochain complexes:
     - 0-cochains ($C^0$): Vertex potentials / state values $s$.
     - 1-cochains ($C^1$): Directed transition costs / edges $c$.
     - Discrete coboundary operator: $d^0: C^0 \to C^1$, where $(d^0 s)(u, v) = s(v) - s(u)$.
     - Exact repair quotient: $Q^1 = C^1 / \operatorname{im} d^0$.
     - Linear Programming (LP) weak duality: Matching primal feasible flows with dual potential certificates.
     - Four-state fail-closed terminal outcomes: exact certificate, typed refusal, $\ell^1$ sparse landing repair, and budget exhaustion (`UNKNOWN`).

5. **Proposal Fidelity Protocol (`030_the_symbol_game_proposal_fidelity_protocol_pfp`):**
   - **The Authority Firewall:** Diagnostic residual evidence and internal metrics ($\Phi_1, \Gamma_2, \Xi$) can *never* self-authorize.
   - Strict Proposer-Host duality: The LLM functions strictly as an untrusted candidate proposer ($P$); the Host ($H$) is an external, sovereign, deterministic verification kernel (e.g., compiled Rust solvers, Lean 4 proof checkers, SMT engines).
   - Attention nullspace projection and RFC 8785 canonical JSON serialization to preserve byte-exact reproducibility.
   - Elimination of self-evaluating LLM feedback loops, hallucinated consensus, and unearned confidence.

6. **Prompt Civilization & Lamarckian Evolution (`040_prompt_civilization_and_lamarckian_evolution`):**
   - Epistemic immune system and population dynamics for reasoning prompts and agent swarms.
   - Explicit lineage tracking with cryptographic SHA-256 parent hashes and mutation deltas.
   - **Lamarckian Adaptation from Typed Failure Receipts:** Phenotypic modifications—specifically antibody rules extracted from counterexamples and cochain obstruction receipts ($\Phi_1 > 0, \Gamma_2 > 0$)—are integrated directly into child prompt genomes.
   - Cemetery DAG mining: Failed reasoning trajectories are not discarded but archived into a directed acyclic graph to mine recurring failure patterns and generate preventive antibodies.
   - Hermetic population separation: Task prompts, mutation operators, evaluators, and orchestrators reside in disjoint populations; no prompt ever evaluates or promotes itself.
   - Multi-objective Pareto selection over exact rational fields $\mathbb{Q}$, inverse lineage PageRank, and anti-hallucination canary panels.

---

### II. Primary Research Mission & Scope

Investigate, synthesize, and formulate a rigorous blueprint for integrating the six foundational estates above into next-generation LLM reasoning architectures. Your research must bridge discrete algebraic topology, formal methods, evolutionary computation, and frontier machine learning.

Conduct your research across the following six core investigative pillars:

#### Pillar 1: Algebraic & Cohomological Formalization of Reasoning Traces
- How can multi-step reasoning trajectories (e.g., mathematical problem solving, code synthesis, logic puzzles) be formally represented as discrete cochain complexes?
- Define the 0-cochain space (state potentials/beliefs), 1-cochain space (inference steps/transitions), and higher $k$-cochains (consistency constraints among parallel sub-arguments).
- Formulate the discrete coboundary operator $d^k$ on reasoning graphs. How does a non-zero coboundary ($d^0 s \neq c$ or $d^1 c \neq 0$) quantify epistemic inconsistency, hallucination, or logical curvature?
- Distinguish between **exact repair** (gauge transformations via local potential shifts that eliminate discrepancies) and **topological obstructions** (closed non-exact cycles that indicate structural contradictions requiring backtracking).
- How does LP duality provide verifiable primal-dual certificates for reasoning steps, allowing an external host to bound inference optimality without relying on model-generated self-confidence?

#### Pillar 2: The Authority Firewall & Sovereign Proposer-Host Architecture
- Compare the "LLM as Proposer, Sovereign Solver as Judge" architecture against existing paradigm frameworks:
  - Process Reward Models (PRMs / Math-Shepherd / Outcome Reward Models)
  - Search algorithms (AlphaGo-style MCTS, Value-guided tree search)
  - Self-Refine / Reflexion / Self-Consistency
  - Interactive Theorem Prover coupling (Lean 4, Isabelle, Coq via LLM tactics)
- Formulate the **Authority Firewall** mathematically: Why must internal diagnostic metrics (entropy, logit confidence, attention nullspace metrics $\Phi_1, \Gamma_2$) be prohibited from granting execution or promotion authority?
- How can deterministic, zero-allocation external solvers (compiled Rust kernels, SMT solvers, integer linear programming engines) be coupled with LLMs via RFC 8785 canonical serialization to achieve fail-closed guarantees under the declared assumptions?
- How does this resolve the "One-Turn Auditor Insufficiency Theorem" proven in `000_pre_genesis`?

#### Pillar 3: Discrete Symmetries, Bianchi Identities & Loop Termination
- Analyze the application of symmetric group actions $S(n)$ and discrete presentation towers (`002_s_n`) to reasoning states.
- How can reasoning states maintain canonical normal forms under permutation of intermediate variables, sub-goals, and equivalent hypotheses (Isomorphism Gauge Normal Form)?
- Formulate discrete analogs of **4D Bianchi identities** and **holonomy cycle detection** on reasoning graphs: How can an external alternator monitor detect whether an LLM is trapped in a cyclical rationalization loop or semantic tautology?
- What are the concrete mathematical conditions for section lifts ($u_N$) and typed retractions ($\widehat{r}_N$) in reasoning: How do we certify that an extended sub-derivation collapses back down to the parent problem state without phantom state injection (`NON_DESCENT`)?

#### Pillar 4: Epistemic Immune Systems & Lamarckian Prompt Civilization
- Design an **Epistemic Immune System (EIS)** for multi-agent reasoning systems based on `040_prompt_civilization_and_lamarckian_evolution`.
- Detail the **Cemetery DAG**: How can failed reasoning traces, ungrounded steps, and refuted candidate proofs be mined to synthesize deterministic antibodies?
- Define the mechanics of **Lamarckian Retro-Inheritance**: How are failure-derived negative constraints injected into subsequent prompt generations with hop-bounded attenuation ($d \le 10$, factor $(1/2)^d$) to prevent prompt context explosion?
- Explain the role of **Hermetic Population Separation**: Why must task execution, mutation, evaluation, and meta-evolution be isolated into disjoint model pools, and what failure modes arise when an agent evaluates its own fitness?
- Formulate the Pareto selection criteria over exact rational fields $\mathbb{Q}$ and inverse lineage PageRank to balance exploration, exploitation, and anti-hallucination canary detection.

#### Pillar 5: System Architecture, Wire Protocols & Implementation Blueprint
- Provide a concrete architectural design for a production-ready reasoning engine implementing this hybrid paradigm.
- Define the **Four-Object Runtime Lifecycle**:
  1. *Problem Carrier Packet* (immutable input specification, declared boundaries).
  2. *Untrusted Candidate Proposal* (LLM output: step transition, tactic, code chunk).
  3. *Host Verifier Contract* (sovereign Rust / Lean 4 / SMT execution rules).
  4. *Verifier Receipt Envelope* (cryptographically signed outcome: exact certificate, typed refusal with failure code, or bounded repair).
- Detail the fail-closed verification pipeline across stages (e.g., cold syntax check $\to$ relational contract fence $\to$ cochain defect audit $\to$ sovereign execution $\to$ receipt minting).
- Provide pseudocode and schema definitions (JSON/YAML or Rust trait definitions) for the core interfaces.

#### Pillar 6: Empirical Benchmark Design & Stress-Testing Scenarios
- How should this hybrid architecture be evaluated against state-of-the-art reasoning baselines (e.g., OpenAI o1/o3-mini, DeepSeek-R1, Run G 2.0 Flash Thinking, Qwen-2.5-Coder)?
- Design experimental testbeds across:
  1. *Formal Mathematics & Olympiad Reasoning* (AIME, Putnam, Lean 4 miniF2F).
  2. *Complex Software Synthesis & Bug Localization* (SWE-bench Verified, repository-scale multi-file refactoring).
  3. *Adversarial & Deceptive Logic Tasks* (tasks designed to induce sycophancy, circular proofs, or false confidence).
  4. *Multi-Step Planning under Hard Constraints* (logistics, sat-planning, scheduling).
- Define quantitative metrics: Verification Efficiency (accuracy per verifier call), Replay Determinism, Antibody Retention Rate (prevention of identical failure re-occurrence), and False-Positive Authority Rate (incidents where an invalid reasoning step was mistakenly authorized).

---

### III. Execution Guidelines & Expected Output Structure

Deliver an exhaustive, publication-grade research monograph organized into the following sections:

1. **Executive Abstract & Architectural Manifesto:** Core thesis, ontological separation, and paradigm shift from ungrounded CoT to externally gated cochain reasoning.
2. **Mathematical Foundations:** Formal definitions of discrete cochains, coboundary operators, potential repair quotients, and primal-dual LP certificates.
3. **The Authority Firewall & Host-Proposer Separation:** Theoretical derivation of firewall necessity, one-turn auditor limits, and fail-closed terminal state machines.
4. **Epistemic Immune Dynamics & Lamarckian Evolution:** Formalization of cemetery DAG mining, antibody extraction, lineage tracking, and Pareto population selection.
5. **Concrete System Architecture & Wire Specifications:** End-to-end dataflow, RFC 8785 packet envelopes, verification gate ladder, and Rust/Python integration interfaces.
6. **Comparative Analysis with Current Paradigms:** Thorough matrix and discussion comparing this architecture against PRMs, MCTS, ReAct, Reflexion, DSPy, and Lean-STaR.
7. **Empirical Evaluation Plan:** Hypotheses, target benchmarks, baselines, and ablation studies.
8. **Failure Modes, Computational Overhead & Boundary Conditions:** Honest accounting of computational costs (LP solving latency, prompt management overhead), expressivity limits of finite carriers, and open theoretical questions.

*Claim Discipline Reminder:* Ensure every claim is explicitly bounded. Do not use hyperbolic verbs ("proves", "guarantees", "flawless", "universal"). Ground every insight in verifiable mathematical constructs, typed receipts, or clear algorithmic formulations.


## CEREBRAS

**Executive Abstract & Architectural Manifesto**  
----------------------------------------------------------------  

Large‑language‑model (LLM) reasoning today is dominated by *self‑generated* heuristics (Chain‑of‑Thought, Tree‑of‑Thought, Reflexion, etc.).  Empirically these pipelines succeed on many benchmarks, yet they share a common structural weakness: the model simultaneously **generates** a proposal *and* **evaluates** it.  This conflation permits *unearned consensus* (the model “believes” its own hallucination) and makes it impossible for a one‑turn auditor to certify that a multi‑step trace respects the original task constraints.  

We propose a **Proposer–Host** architecture that restores the classical separation between *untrusted* candidate generation and *trusted* verification.  The LLM is reduced to a **pure proposal engine** that emits discrete, formally‑typed inference steps.  A sovereign verifier (implemented in a compiled, formally‑verified language such as Rust, Lean 4, or an SMT solver) consumes these steps, checks them against a **cochain‑obstruction** model, and returns a **cryptographically signed receipt**.  The verifier is the only entity that can advance the reasoning state; the LLM never self‑authorises any transition.  

The architecture is built on three mathematically‑grounded pillars:

1. **Algebraic‑topological representation of reasoning traces** (discrete cochain complexes, coboundary operators, exact vs. non‑exact cycles).  
2. **Authority Firewall** that formally forbids any internal diagnostic metric from granting execution authority, thereby satisfying the *One‑Turn Auditor Insufficiency Theorem* (a single‑step observer cannot guarantee global correctness).  
3. **Epistemic Immune System (EIS)** that records every failure as a *cochain obstruction* and evolves prompt genomes via Lamarckian retro‑inheritance, ensuring that the same structural mistake is not repeated.

The remainder of this monograph details each component, the required formalism, the system design, and an evaluation plan.  All claims are qualified by explicit assumptions (e.g., finite‑length problem carriers, deterministic host kernels, bounded LP solving time) and no universal guarantees are asserted.

---

## 1. Mathematical Foundations

### 1.1 Discrete Cochain Complexes for Reasoning Traces

A **reasoning trace** is a finite directed acyclic graph (DAG)  

\[
\mathcal{G} = (V, E),\qquad V = \{v_0,\dots,v_T\},
\]

where each vertex \(v_t\) encodes a *state* (a set of logical formulas, a program snapshot, or a belief vector) and each edge \(e = (v_i\rightarrow v_j)\) encodes an *inference step* (application of a rule, a code edit, etc.).  We view \(\mathcal{G}\) as a **cellular complex**:

- **0‑cells** (vertices) → 0‑cochains \(C^0 = \mathbb{R}^{|V|}\) or, for exact reasoning, the vector space over a ground field \(\mathbb{F}\) (often \(\mathbb{Q}\) or a finite field \(\mathbb{F}_p\)).  
- **1‑cells** (edges) → 1‑cochains \(C^1 = \mathbb{R}^{|E|}\).  
- **Higher‑cells** (e.g., commutative squares, parallel sub‑derivations) → \(k\)-cochains \(C^k\) for \(k\ge 2\).  

A **discrete coboundary operator**  

\[
d^k : C^k \longrightarrow C^{k+1}
\]

is defined in the usual combinatorial way:

\[
(d^0 s)(e = (u\!\to\!v)) = s(v) - s(u), \qquad
(d^1 c)(\sigma) = \sum_{e\in\partial \sigma} \epsilon(e,\sigma)\,c(e),
\]

where \(\epsilon(e,\sigma)\in\{-1,+1\}\) encodes the orientation of edge \(e\) in the higher‑cell \(\sigma\).  

#### 1.1.1 Epistemic Inconsistency as Non‑Zero Coboundary  

- **Exactness**: If a 0‑cochain \(s\) (state potentials) exists such that \(d^0 s = c\) (the recorded edge costs), then the trace is *gauge‑equivalent* to a consistent derivation; any discrepancy can be removed by shifting potentials (a “local re‑calibration”).  

- **Non‑exactness**: When \(c\notin\operatorname{im} d^0\) (i.e., \(d^0 s \neq c\) for any \(s\)), the trace contains a **cochain obstruction**.  The obstruction may be detected already at the 1‑cochain level via a non‑zero 2‑coboundary:

\[
d^1 c \neq 0 \quad\Longrightarrow\quad \exists\ \sigma\ \text{(closed loop)}:\ \sum_{e\in\partial\sigma} c(e) \neq 0 .
\]

Interpretations:

| Coboundary | Interpretation |
|------------|----------------|
| \(d^0 s \neq c\) | The claimed transition cost does not match any underlying state potential → *hallucinated step* or *mis‑aligned inference*. |
| \(d^1 c \neq 0\) | A cycle of steps fails to close → *logical curvature* (e.g., contradictory lemmas, infinite loops). |
| Higher‑order \(d^k\) non‑zero | Incompatibility among parallel sub‑derivations (e.g., two independent proof branches that cannot be simultaneously satisfied). |

Thus **epistemic inconsistency** is precisely the failure of the cochain complex to be exact.

### 1.2 Exact Repair vs. Topological Obstructions  

- **Exact Repair**: If an obstruction lives in the image of a lower coboundary (i.e. \(c = d^0 s + \delta\) with \(\delta\) small), we can *repair* the trace by adjusting potentials \(s\) (a gauge transformation).  The repair is **local** and can be expressed as a linear program (LP) that minimizes \(\|\delta\|_1\) subject to the constraints imposed by the host’s specification.

- **Topological Obstruction**: If the obstruction lies in the **cohomology** group  

\[
H^1(\mathcal{G}) = \ker d^1 / \operatorname{im} d^0,
\]

it cannot be eliminated by any local potential shift.  The trace must be **backtracked** to an earlier vertex where the cycle is broken.  In practice this corresponds to a *branch‑pruning* operation in a tree‑search or a *re‑prompt* with a new hypothesis.

### 1.3 Linear‑Programming Duality as Verifiable Certificates  

Consider the primal LP that seeks a feasible flow \(c\in C^1\) respecting the host’s relational contract \(R\):

\[
\begin{aligned}
\text{minimize}\quad & \mathbf{1}^\top c \\
\text{s.t.}\quad & A c = b, \\
& c \ge 0,
\end{aligned}
\tag{P}
\]

where \(A\) encodes the linearized constraints of the host (e.g., type‑preserving, resource bounds).  
The dual LP is  

\[
\begin{aligned}
\text{maximize}\quad & b^\top y \\
\text{s.t.}\quad & A^\top y \le \mathbf{1},
\end{aligned}
\tag{D}
\]

with dual variables \(y\) interpreted as **potential certificates** (0‑cochain values).  Weak duality guarantees  

\[
b^\top y \le \mathbf{1}^\top c,
\]

so any feasible dual solution provides a *lower bound* on the cost of any admissible primal flow.  The host can therefore accept a proposal **iff** the primal cost equals the dual bound (strong duality holds), which can be verified *without* trusting the LLM’s own confidence scores.  The dual potentials \(y\) become part of the receipt (see §5).

---

## 2. The Authority Firewall & Host‑Proposer Separation

### 2.1 Formal Statement of the Authority Firewall  

Let \(\Phi\) denote the internal diagnostic vector of an LLM (entropy of the token distribution, attention‑nullspace metrics, logit‑confidence, etc.).  The **Authority Firewall** requires that for any execution step \(e\) emitted by the LLM:

\[
\boxed{\Phi \;\not\!\!\rightarrow\; \text{grant}(\,e\,)}
\qquad\text{(no internal metric may authorize a transition).}
\]

In other words, the *only* admissible authority function is a deterministic, external predicate  

\[
\operatorname{grant} : \mathcal{E} \times \mathcal{S} \to \{0,1\},
\]

where \(\mathcal{E}\) is the space of candidate steps and \(\mathcal{S}\) the current verified state.  The predicate is implemented by a **sovereign host** that is:

- **Deterministic** (pure functional semantics, no stochastic internal state).  
- **Zero‑allocation** (no dynamic memory that can be poisoned by the LLM).  
- **Formally verified** (type‑checked, model‑checked, or proved correct in a proof assistant).  

### 2.2 Relation to the One‑Turn Auditor Insufficiency Theorem  

*Theorem (One‑Turn Auditor Insufficiency).*  
Given a reasoning trace of length \(T>1\), any auditor that observes only the transition \((v_t\to v_{t+1})\) cannot, under the assumptions of `000_pre_genesis`, certify that the global invariant (e.g., preservation of the original task constraints) holds at step \(T\).

*Proof Sketch.*  
The auditor’s view is a projection \(\pi_t : \mathcal{G}\to (v_t,v_{t+1})\).  Since the underlying system state space is unbounded (the LLM may inject hidden symbols), there exist two extensions \(\mathcal{G}_1,\mathcal{G}_2\) that share the same projection but differ on later vertices.  The auditor cannot distinguish them, violating the definition of a *complete* verifier.  ∎  

The Authority Firewall forces the auditor to be *external* and to have access to the *entire* trace (via replay) before granting any transition, thereby satisfying the theorem’s necessary condition.

### 2.3 Integration with Deterministic Hosts  

A **host kernel** \(H\) is a pure function  

\[
H : \mathcal{P} \times \mathcal{C} \to \mathcal{R},
\]

where  

- \(\mathcal{P}\) – the *Problem Carrier Packet* (immutable specification).  
- \(\mathcal{C}\) – the *Candidate Proposal* (a JSON‑encoded list of steps, each step typed by a signature).  
- \(\mathcal{R}\) – a *Receipt* (signed by the host’s private key).  

Because \(H\) is compiled (e.g., Rust `no_std` binary) and formally verified (e.g., using `creusot` or `prusti`), it cannot be influenced by the LLM’s internal metrics.  The only communication channel is the **RFC 8785 canonical JSON** serialization, guaranteeing byte‑exact reproducibility and eliminating nondeterminism due to whitespace or ordering.

The verification pipeline thus respects the firewall:

1. **LLM → Proposal** (untrusted, may contain arbitrary strings).  
2. **Serializer → Host** (canonical, deterministic).  
3. **Host** evaluates the proposal *against* the cochain obstruction model (see §1).  
4. **Host** emits a signed receipt (exact, refusal, or bounded repair).  

Only after receipt validation does the system advance to the next turn, satisfying the *full‑history* auditor requirement.

---

## 3. Discrete Symmetries, Bianchi Identities & Loop Termination

### 3.1 Symmetric‑Group Action on Reasoning States  

Let \(S_n\) be the permutation group acting on the set of *intermediate variables* \(\{x_1,\dots,x_n\}\).  For any reasoning state \(v\) we define the **orbit**  

\[
\mathcal{O}(v) = \{ \sigma\cdot v \mid \sigma\in S_n\},
\]

where \(\sigma\cdot v\) permutes the names of the variables while preserving their logical relationships.  A **canonical representative** can be obtained by sorting variables according to a deterministic total order (e.g., lexicographic on their hash).  The host enforces that each submitted step respects this **Isomorphism Gauge Normal Form** (IGNF); any deviation is rejected as a *typed refusal*.

### 3.2 Discrete 4‑D Bianchi Identities  

In differential geometry the Bianchi identity states that the antisymmetrized covariant derivative of the curvature tensor vanishes.  Discretely, for a reasoning graph we can define a **curvature 2‑cochain** \(K\in C^2\) as the failure of the coboundary to be closed:

\[
K = d^1 c .
\]

The **discrete Bianchi identity** is the condition  

\[
d^2 K = 0 .
\]

When the host computes \(K\) and finds \(d^2 K \neq 0\), it signals a **higher‑order inconsistency** (e.g., a proof that simultaneously asserts \(A\Rightarrow B\) and \(B\Rightarrow A\) while also containing a third clause that contradicts the transitive closure).  The host therefore aborts the current branch and returns a *repair receipt* that includes the offending 2‑cell.

### 3.3 Holonomy Cycle Detection  

A **holonomy** in this setting is the accumulated cost around a closed loop \(\sigma\) in the reasoning graph:

\[
\operatorname{Hol}(\sigma) = \sum_{e\in\partial\sigma} c(e).
\]

If \(\operatorname{Hol}(\sigma) \neq 0\) for any simple cycle, the host flags a **non‑descent** condition (`NON_DESCENT`).  The detection algorithm is linear‑time (e.g., Tarjan’s strongly connected components) because the graph is a DAG; cycles can only appear if the LLM deliberately repeats a prior state, which is treated as a *semantic tautology* and rejected.

### 3.4 Section Lifts and Typed Retractions  

- **Section lift** \(u_N : S_n \to \mathcal{G}_N\) injects a *Genesis* state into the reasoning graph.  The host requires that for any lifted state there exists a **typed retraction**  

\[
\widehat{r}_N : \mathcal{G}_N \to S_n, \qquad \widehat{r}_N\!\bigl(u_N(v)\bigr)=\operatorname{inl}(v),
\]

where `inl` denotes the left injection into a sum type (the host’s internal representation).  The retraction guarantees that no *phantom* information is introduced: the lifted sub‑derivation collapses back to the original state without new symbols.  Violation of this contract yields a *typed refusal* with error code `E_NON_DESCENT`.

---

## 4. Epistemic Immune Dynamics & Lamarckian Prompt Civilization

### 4.1 Cemetery DAG of Failed Traces  

Define the **Cemetery DAG** \(\mathcal{D} = (F, \rightarrow)\) where each node \(f\in F\) stores a *failure receipt* \(\rho_f\) produced by the host (e.g., “cochain obstruction \(\Phi_1>0\)”).  Edges encode *derivation ancestry*: if proposal \(p\) was generated from a parent prompt \(p'\) (via mutation), then the failure node of \(p\) points to that of \(p'\).  

Mining \(\mathcal{D}\) proceeds as follows:

1. **Pattern extraction** – frequent sub‑graphs (e.g., the same obstruction pattern \(\Phi_1>0\) appearing in many leaves) are identified using graph‑mining algorithms (gSpan, Subgraph2Vec).  
2. **Antibody synthesis** – each pattern yields a deterministic *negative constraint* (a clause in a SAT‑style “antibody” set) that can be added to any future prompt before generation.  
3. **Versioning** – antibodies are versioned with a *generation counter*; older antibodies decay exponentially (factor \((1/2)^d\) where \(d\) is hop distance from the current leaf) to prevent over‑constraining the search space.

### 4.2 Lamarckian Retro‑Inheritance  

When a prompt \(P\) produces a failure receipt \(\rho\), the **retro‑inheritance operator** \(\mathcal{L}\) updates the genome of its children:

\[
\operatorname{genome}(P_{\text{child}}) \leftarrow \operatorname{genome}(P) \cup \operatorname{encode}(\rho).
\]

The encoding is a compact, deterministic transformation (e.g., `SHA256(parent_hash) || "Φ1>0"`).  Because the mutation step is *external* (performed by a separate orchestrator model), the child prompt never evaluates its own fitness; instead, the orchestrator evaluates the child against a *fixed* validation set, preserving **Hermetic Population Separation**.

### 4.3 Hermetic Population Separation  

Four disjoint populations are maintained:

| Population | Role | Allowed Interactions |
|------------|------|----------------------|
| **Task Pool** | Holds immutable problem carriers \(\mathcal{P}\) | No mutation, read‑only. |
| **Mutation Pool** | Generates new prompt genomes from parents | Receives only failure receipts, never receives its own fitness scores. |
| **Evaluation Pool** | Executes the Host kernel on proposals | Reads only serialized proposals, never writes to the mutation pool. |
| **Meta‑Evolution Pool** | Performs selection, hyper‑parameter tuning | Consumes receipts and lineage metrics, outputs new mutation policies. |

Violating this separation (e.g., allowing a prompt to self‑evaluate) re‑introduces *sycophancy* and collapses the immune dynamics.

### 4.4 Pareto Selection over Exact Rational Fields  

Each candidate \(c\) is assigned a vector of objectives:

\[
\mathbf{o}(c) = \bigl( \underbrace{\text{VerificationCost}(c)}_{\in \mathbb{Q}_{\ge0}},\;
\underbrace{\text{InverseLineagePageRank}(c)}_{\in \mathbb{R}_{\ge0}},\;
\underbrace{\text{HallucinationCanaryScore}(c)}_{\in \{0,1\}} \bigr).
\]

- **VerificationCost** – total LP cost of the accepted steps (exact rational value).  
- **InverseLineagePageRank** – higher for prompts whose ancestors have low PageRank (encourages exploration).  
- **HallucinationCanaryScore** – binary indicator from a deterministic “canary” test suite (e.g., a set of known‑false statements).  

Pareto dominance is defined component‑wise; the selection algorithm retains the *non‑dominated* frontier and samples proportionally to a temperature‑scaled softmax over the frontier’s crowding distance.  This yields a balanced trade‑off between efficiency, novelty, and safety.

---

## 5. Concrete System Architecture & Wire Protocols  

### 5.1 Four‑Object Runtime Lifecycle  

| Stage | Object | Contents | Guarantees |
|------|--------|----------|------------|
| 1️⃣ | **Problem Carrier Packet** (`P`) | Immutable JSON: `{ "task_id": "...", "spec": {...}, "constraints": {...} }` | Signed by dataset curator; never mutated. |
| 2️⃣ | **Untrusted Candidate Proposal** (`C`) | JSON array of steps, each step typed (e.g., `"type":"apply_rule","payload":{...}`) | Serialized via RFC 8785; may be malformed – host will reject. |
| 3️⃣ | **Host Verifier Contract** (`V`) | Rust/Lean/SMT compiled binary; deterministic function `verify(P, C) -> R`. | Proven memory‑safe; no external I/O; deterministic output. |
| 4️⃣ | **Verifier Receipt Envelope** (`R`) | Signed CBOR: `{ "status":"CERT", "dual_potentials": [...], "lp_cost": "3/7", "signature": "0x..." }` | Cryptographically signed with host’s private key; tamper‑evident. |

### 5.2 Pipeline  

```
┌───────────────────────┐
│   Problem Carrier (P) │
└─────────────┬─────────┘
              │  (immutable)
              ▼
   ┌─────────────────────┐
   │   LLM (Proposer)    │
   │  generate C_i       │
   └───────┬─────────────┘
           │  RFC‑8785 serialize
           ▼
   ┌─────────────────────┐
   │   Host Verifier (V) │
   │  verify(P, C_i) → R │
   └───────┬─────────────┘
           │  signed receipt
           ▼
   ┌─────────────────────┐
   │   Receipt Store (R) │
   └───────┬─────────────┘
           │  if R.status==CERT
           ▼
   ┌─────────────────────┐
   │   Next Turn (t+1)   │
   └─────────────────────┘
```

If `R.status` is `REFUSE` or `REPAIR`, the orchestrator may invoke a *repair LP* using the dual potentials supplied in the receipt, generate a new proposal, or abort the trace.

### 5.3 Interface Specification (Rust‑like Traits)

```rust
/// Immutable problem specification.
#[derive(Serialize, Deserialize)]
pub struct ProblemPacket {
    pub task_id: String,
    pub spec: serde_json::Value,
    pub constraints: serde_json::Value,
}

/// Single inference step emitted by the LLM.
#[derive(Serialize, Deserialize)]
pub struct Step {
    pub kind: StepKind,
    pub payload: serde_json::Value,
}

/// Typed collection of steps.
#[derive(Serialize, Deserialize)]
pub struct Proposal {
    pub steps: Vec<Step>,
    pub parent_hash: Option<[u8; 32]>, // for lineage tracking
}

/// Verification receipt.
#[derive(Serialize, Deserialize)]
pub enum Receipt {
    Cert {
        dual_potentials: Vec<Rational>,
        lp_cost: Rational,
        signature: Vec<u8>,
    },
    Refuse {
        error_code: u16,
        message: String,
        signature: Vec<u8>,
    },
    Repair {
        repaired_steps: Vec<Step>,
        budget_used: Rational,
        signature: Vec<u8>,
    },
}
```

The host implements a single trait:

```rust
pub trait Verifier {
    fn verify(&self, prob: &ProblemPacket, prop: &Proposal) -> Receipt;
}
```

All communication uses **RFC 8785 canonical JSON** for `ProblemPacket` and `Proposal`, and **CBOR** for `Receipt` (deterministic encoding).  The host’s public key is advertised in a trusted registry; the orchestrator validates signatures before accepting a receipt.

### 5.4 Fail‑Closed Verification Ladder  

1. **Syntax Check** – JSON schema validation (reject malformed proposals).  
2. **Contract Fence** – Ensure every `Step.kind` is allowed by `ProblemPacket.constraints`.  
3. **Cochain Defect Audit** – Compute \(d^0 s\) and \(d^1 c\); if non‑zero, flag obstruction.  
4. **Sovereign Execution** – Run the LP or SMT check; if infeasible, return `REFUSE`.  
5. **Receipt Minting** – Sign the outcome; expose only the minimal data needed for downstream auditing.  

Any failure at an earlier stage aborts the pipeline before expensive computation, guaranteeing *fail‑closed* behaviour.

---

## 6. Comparative Analysis with Current Paradigms  

| Dimension | Proposed Proposer‑Host (PH) | PRM / Outcome‑Reward | MCTS‑Style Search | Reflexion / Self‑Consistency | Lean‑STaR (LLM‑tactics) |
|-----------|----------------------------|----------------------|-------------------|------------------------------|------------------------|
| **Authority** | External deterministic host (no internal metric) | Internal reward model (learned) | Internal value network (learned) | Internal self‑evaluation (LLM) | External prover (Lean) but LLM also *generates* tactics |
| **Invariant Guarantees** | Exact LP/SMT certificates; cochain exactness | Empirical (high‑reward) | Empirical (value consistency) | Empirical (self‑agreement) | Formal proof only if prover succeeds |
| **One‑Turn Auditor** | Full‑history replay enforced by host | No (single‑step reward) | No (tree‑search limited depth) | No (self‑audit limited) | No (tactic generation still one‑turn) |
| **Computational Overhead** | LP/SMT solve per step (poly‑time, often cheap) | Extra forward passes (GPU) | Tree expansion + simulation (GPU/CPU) | Extra self‑generation passes (GPU) | External prover (may be costly) |
| **Failure‑Mode Transparency** | Receipts encode exact obstruction (Φ, Γ) | Implicit in reward drop | Implicit in value error | Implicit in self‑consistency loss | Implicit in tactic failure |
| **Scalability** | Linear in number of steps; parallel host calls possible | Scales with model size | Scales with simulation budget | Scales with number of reflections | Scales with prover capacity |

The PH architecture thus replaces *learned* authority with *formal* authority, providing verifiable certificates at the cost of deterministic LP/SMT solving.  In practice the overhead is modest (sub‑millisecond LP solves for typical arithmetic constraints) and can be amortized across many parallel proposals.

---

## 7. Empirical Evaluation Plan

### 7.1 Benchmarks  

| Suite | Task Type | Representative Metrics |
|-------|-----------|--------------------------|
| **MiniF2F‑Lean** | Formal mathematics (proofs in Lean 4) | % of problems solved with certified receipt, average LP cost |
| **AIME‑Synthetic** | Olympiad‑style algebraic problems (no external prover) | Correctness after host verification, number of repair cycles |
| **SWE‑Bench‑Verified** | Multi‑file code synthesis with unit‑test verification | % of generated programs passing host‑compiled test harness |
| **Deceptive Logic** | Designed to induce sycophancy (e.g., “prove that 2+2=5”) | False‑Positive Authority Rate (FPAR) |
| **Sat‑Planning** | Hard combinatorial constraints (MAX‑SAT, Job‑Shop) | Verification Efficiency (seconds per LP/SMT call) |

### 7.2 Metrics  

| Metric | Definition |
|--------|------------|
| **Verification Efficiency (VE)** | Total wall‑clock time spent in host verification divided by number of accepted steps. |
| **Replay Determinism (RD)** | Fraction of runs where replaying the same proposal sequence yields identical receipts. |
| **Antibody Retention Rate (ARR)** | Proportion of previously observed cochain obstructions that are *not* repeated after Lamarckian inheritance. |
| **False‑Positive Authority Rate (FPAR)** | Number of `CERT` receipts issued for proposals that violate the original problem specification, divided by total certificates. |
| **Repair Cycle Count (RCC)** | Average number of repair LP invocations per successful trace. |

### 7.3 Experimental Design  

1. **Baseline Comparisons** – Run each benchmark with (a) the PH system, (b) a strong CoT‑only LLM (e.g., GPT‑4), (c) a PRM‑augmented model, and (d) a Lean‑STaR pipeline.  
2. **Ablation Studies** – Disable (i) cochain obstruction checking, (ii) the Authority Firewall (allow internal metrics to grant), (iii) Lamarckian inheritance, and measure impact on ARR and FPAR.  
3. **Scalability Stress Test** – Vary the number of parallel proposals (from 1 to 256) and record VE and RD.  
4. **Adversarial Attack** – Inject crafted prompts that aim to exploit any residual self‑evaluation path; verify that the host never authorises a violating step.  

Statistical significance will be assessed via bootstrapped confidence intervals (95 % CI) over at least 30 random seeds per configuration.

---

## 8. Failure Modes, Computational Overhead & Boundary Conditions

| Failure Mode | Origin | Mitigation |
|--------------|--------|------------|
| **Cyclic Reasoning (NON_DESCENT)** | LLM repeats a prior state without progress. | Holonomy detection (zero‑cost cycle check) → immediate `REFUSE`. |
| **Undetected Obstruction (Exact Repair Miss)** | LP solver returns a feasible flow that still hides a hidden higher‑order obstruction. | Post‑solve Bianchi check (`d^2 K = 0`). |
| **Prompt Bloat** | Unlimited mutation depth leads to excessively large JSON proposals. | Hard cap on proposal size (e.g., 64 KB) and exponential decay of inherited antibodies. |
| **Host Exhaustion** | LP/SMT solve exceeds time budget. | Time‑budgeted LP (early termination) returns `REPAIR` with budget‑exhausted flag. |
| **Signature Forgery** | Malicious actor attempts to fabricate receipts. | Use industry‑standard elliptic‑curve signatures (e.g., Ed25519) and enforce strict key‑rotation policy. |

### 8.1 Computational Overhead  

- **LP Solving** – For typical arithmetic or type‑checking constraints, interior‑point methods solve in \(O(n^{3})\) time with \(n\) the number of steps (often < 100). Empirically on a modern CPU this is < 5 ms.  
- **SMT Solving** – Worst‑case exponential, but the host restricts to quantifier‑free fragments (QF_UF, QF_LIA) where modern solvers (Z3, CVC5) solve most instances in sub‑second time.  
- **Serialization** – RFC 8785 JSON canonicalization is linear in input size; negligible compared to verification.  
- **Memory** – Host kernels run in a sandbox with a fixed memory ceiling (e.g., 256 MiB) to guarantee deterministic behaviour.  

Overall, the *per‑step* overhead is bounded by a small constant (≤ 10 ms) under the assumption that the problem carrier remains finite and the cochain obstruction graph does not explode combinatorially (a condition enforced by the **Typed Retraction** contract).

### 8.2 Expressivity Limits  

The framework assumes that every reasoning step can be expressed as a linear relation (or a conjunction of linear relations) amenable to LP/SMT encoding.  Purely *non‑linear* domains (e.g., higher‑order functional programs) require an additional *abstraction layer* (e.g., encoding via uninterpreted functions) that may introduce incompleteness.  In such cases the host can still emit a `REFUSE` receipt, but the system cannot guarantee that a correct solution exists within the prescribed language.

### 8.3 Open Theoretical Questions  

1. **Cohomology of Reasoning Graphs** – Can we characterize the typical size of \(H^1(\mathcal{G})\) for natural‑language problem statements?  
2. **Optimality of LP Dual Certificates** – Under what conditions does the LP dual bound coincide with the true minimal proof cost?  
3. **Complexity of Cemetery DAG Mining** – Is there a polynomial‑time algorithm for extracting a minimal set of antibodies that covers all observed obstructions?  

These questions define a research agenda for future work.

---

### Concluding Remarks  

The **Proposer–Host** paradigm, grounded in discrete cochain topology, deterministic authority firewalls, and Lamarckian immune dynamics, offers a principled route to *verifiable* LLM reasoning.  By externalising all authority to formally verified kernels and by treating every failure as a mathematically tractable obstruction, the architecture eliminates the core failure modes of ungrounded self‑evaluation while preserving the expressive flexibility of large language models.  The blueprint presented here details the necessary mathematical formalism, system design, and empirical evaluation plan to instantiate such a system at production scale.  Further work will explore richer cohomological invariants, tighter integration with interactive theorem provers, and large‑scale deployment in multi‑agent reasoning ecosystems.


---


## DEEPSEEK V4

# Externally Gated Cochain Reasoning: A Research Monograph on Discrete Algebraic Verification, Authority Firewalls, and Epistemic Immune Dynamics for Large Language Model Inference

---

## 1. Executive Abstract & Architectural Manifesto

### 1.1 Core Thesis

Contemporary LLM reasoning architectures operate on a fundamental structural vulnerability: the same stochastic process that generates candidate reasoning steps also evaluates their correctness. This collapse of proposer and judge roles into a single autoregressive substrate produces systematic failure modes—sycophantic consensus, cascading state loss, absence of conservation invariants, and epistemic catastrophic forgetting—that cannot be resolved by scaling model parameters or refining prompt heuristics alone.

This monograph specifies and analyzes an alternative architectural paradigm: **externally gated cochain reasoning**, in which the LLM functions strictly as an untrusted candidate proposer, while a sovereign deterministic verification kernel holds exclusive authority to validate, repair, or refuse proposed reasoning transitions. The theoretical substrate integrates discrete algebraic topology (cochain complexes and coboundary operators), formal-methods authority separation (proposer–host duality with fail-closed terminal states), and bio-inspired evolutionary dynamics (epistemic immune systems with Lamarckian antibody inheritance).

### 1.2 Ontological Separation

The architecture enforces a tripartite ontological distinction that is absent from current paradigms:

1. **Genesis (Blind Derivation Stage):** The irreducible, observation-driven progression of reasoning states, governed by the principle that successor states may contain only structure forced by unresolved obstructions at predecessor states. No mathematical realization possesses authority to extend the derivation state.

2. **MSS-N (External Specification Atlas):** A finite, human-authored specification of admissible structural transitions, expressed as typed relational obligations rather than execution receipts. An atlas row constitutes an obligation to be discharged, not a certificate of discharge.

3. **Symbol Game (Host Evaluation Protocol):** The external verification protocol through which candidate proposals are tested against atlas obligations, with four fail-closed terminal outcomes: exact certificate, typed refusal, sparse landing repair, or budget exhaustion (`UNKNOWN`).

This separation dissolves the self-evaluation feedback loop that characterizes Reflexion, Self-Refine, and related prompt-level self-improvement methods.

### 1.3 Paradigm Shift

The transition from ungrounded chain-of-thought to externally gated cochain reasoning is not incremental. It replaces the question "Is this reasoning step plausible?" (answered by a model's internal probability distribution) with "Does this proposed transition satisfy the discrete coboundary condition $d^0 s = c$ within declared budget constraints?" (answered by a deterministic external solver). Plausibility is demoted from an authorization criterion to a proposal heuristic. Correctness is promoted from a statistical estimate to a constructive certificate.

---

## 2. Mathematical Foundations

### 2.1 Discrete Cochain Complexes for Reasoning Traces

**Definition 2.1 (Reasoning Cochain Complex).** Let $G = (V, E)$ be a directed graph whose vertices $V$ represent reasoning states (partial solutions, proof states, program configurations) and whose directed edges $E$ represent admissible inference transitions (tactic applications, code edits, logical deductions). A **reasoning cochain complex** is a sequence of abelian groups and homomorphisms:

$$0 \to C^0(G) \xrightarrow{d^0} C^1(G) \xrightarrow{d^1} C^2(G) \to \cdots$$

where:

- $C^0(G) = \{s: V \to \mathbb{R}\}$ is the **0-cochain space** of **state potentials** (belief values, correctness scores, or resource levels at each vertex).
- $C^1(G) = \{c: E \to \mathbb{R}\}$ is the **1-cochain space** of **transition costs** (inference step costs, logical distances, or resource expenditures along directed edges).
- $C^2(G) = \{t: T \to \mathbb{R}\}$ is the **2-cochain space** of **triangular consistency constraints**, where $T$ is the set of directed triangles $(u,v,w)$ in $G$.
- The **discrete coboundary operator** $d^0: C^0 \to C^1$ is defined by:

$$(d^0 s)(u, v) = s(v) - s(u) \quad \forall (u,v) \in E$$

- The **second coboundary operator** $d^1: C^1 \to C^2$ is defined by:

$$(d^1 c)(u, v, w) = c(v, w) - c(u, w) + c(u, v) \quad \forall (u,v,w) \in T$$

The fundamental property $d^1 \circ d^0 = 0$ holds by construction: for any $s \in C^0$ and any triangle $(u,v,w)$:

$$(d^1 d^0 s)(u,v,w) = (s(w) - s(v)) - (s(w) - s(u)) + (s(v) - s(u)) = 0$$

This chain-complex condition ensures that potential-derived edge costs are automatically triangularly consistent—a discrete analog of the statement that gradient fields are curl-free.

### 2.2 Cohomological Interpretation of Reasoning Failures

**Definition 2.2 (Cochain Defect).** Given an observed edge cost assignment $c \in C^1$ and a proposed potential assignment $s \in C^0$, the **cochain defect** is:

$$\Delta = c - d^0 s \in C^1$$

The **$\ell^1$ defect norm** $\|\Delta\|_1 = \sum_{e \in E} |\Delta(e)|$ quantifies total inconsistency between declared transition costs and the best-fitting potential function.

**Definition 2.3 (Exact Repair).** An edge cost assignment $c$ is **exactly repairable** if there exists $s \in C^0$ such that $c = d^0 s$. In this case, $c$ is a **coboundary**. The repair operation $c \mapsto c - d^0 s$ is a **gauge transformation**: it eliminates all edge discrepancies by shifting vertex potentials, corresponding to a global reparameterization of the reasoning state without altering the logical content.

**Definition 2.4 (Topological Obstruction).** An edge cost assignment $c$ is **topologically obstructed** if $d^1 c \neq 0$. That is, there exists a directed triangle $(u,v,w)$ such that:

$$c(v,w) - c(u,w) + c(u,v) \neq 0$$

This condition indicates a **non-exact cycle**: a closed reasoning loop whose accumulated cost is path-dependent, signaling a structural contradiction that cannot be repaired by potential shifts alone. The obstruction class resides in the first cohomology group $H^1(G) = \ker d^1 / \operatorname{im} d^0$.

**Proposition 2.5 (Dichotomy of Reasoning Defects).** Every cochain defect $\Delta$ admits a unique orthogonal decomposition:

$$\Delta = \Delta_{\text{exact}} + \Delta_{\text{harmonic}}$$

where $\Delta_{\text{exact}} \in \operatorname{im} d^0$ is the exactly repairable component (eliminable by potential shift) and $\Delta_{\text{harmonic}} \in \ker d^1 \cap (\operatorname{im} d^0)^\perp$ is the topologically obstructed component (requiring backtracking or structural reframing). This decomposition is unique with respect to the $\ell^2$ inner product on $C^1(G)$.

*Proof sketch:* By the Hodge decomposition theorem for finite-dimensional cochain complexes with inner product structure, $C^1 = \operatorname{im} d^0 \oplus \ker d^1 \oplus (\text{coexact space})$. Since $\ker d^1 \supseteq \operatorname{im} d^0$, the obstruction component lies in $\ker d^1 \cap (\operatorname{im} d^0)^\perp$. □

### 2.3 Linear Programming Duality for Reasoning Certificates

The repair problem admits an LP formulation that provides verifiable primal-dual certificates:

**Primal (Repair LP):**

$$\min_{s \in C^0} \sum_{e \in E} w_e |c(e) - (d^0 s)(e)|$$

where $w_e > 0$ are edge weights. The LP relaxation replaces $|\cdot|$ with auxiliary variables $z_e \geq \pm(c(e) - (d^0 s)(e))$.

**Dual (Certificate LP):**

$$\max_{y \in \mathbb{R}^{|E|}} \sum_{e \in E} c(e) y_e \quad \text{subject to} \quad \sum_{e \in \operatorname{out}(v)} y_e - \sum_{e \in \operatorname{in}(v)} y_e = 0 \quad \forall v \in V, \; |y_e| \leq w_e$$

The dual variables $y_e$ are **flow certificates**: they assign directed flows to edges such that conservation holds at every vertex, and the dual objective bounds the primal optimal value. **LP weak duality** ensures that for any feasible primal $s$ and dual $y$:

$$\sum_{e} c(e) y_e \leq \sum_{e} w_e |c(e) - (d^0 s)(e)|$$

This inequality provides an **external verification bound**: the host solver can certify that no potential assignment achieves defect norm below the dual objective, without trusting any model-generated confidence estimate.

### 2.4 Four-State Fail-Closed Terminal Outcomes

The verification pipeline terminates in exactly one of four states:

| State | Condition | Host Action |
|-------|-----------|-------------|
| **Exact Certificate** | $\|c - d^0 s\|_1 = 0$ for some $s$ | Mint signed certificate; authorize continuation |
| **Typed Refusal** | $\|d^1 c\|_1 > 0$ and $\|d^1 c\|_1 > \tau_{\text{obstruction}}$ | Emit typed failure code; block continuation |
| **Sparse Landing** | $0 < \|c - d^0 s\|_1 \leq \tau_{\text{repair}}$ | Authorize bounded repair; issue provisional receipt |
| **Budget Exhaustion** | LP solver reaches timeout or iteration limit | Return `UNKNOWN`; refuse authorization |

The `UNKNOWN` state is a **fail-closed** default: absence of certificate is treated as absence of authority.

---

## 3. The Authority Firewall & Host–Proposer Separation

### 3.1 The One-Turn Auditor Insufficiency Theorem

**Theorem 3.1 (One-Turn Auditor Insufficiency).** Let $\mathcal{A}$ be an evaluator that observes only the local transition $(t \to t+1)$ from a reasoning trace. Then $\mathcal{A}$ cannot reliably certify the correctness of step $t+1$ with respect to the original task specification $\mathcal{P}$.

*Proof.* Consider two reasoning traces $\tau_1$ and $\tau_2$ that are identical at step $t$ but diverge at step $t+1$:

- $\tau_1$: $s_{t+1}$ is logically entailed by $s_t$ and $\mathcal{P}$.
- $\tau_2$: $s_{t+1}$ is logically entailed by $s_t$ but contradicts an earlier constraint $\mathcal{P}_j$ that was implicitly encoded in $s_{t-k}$ for some $k > 0$.

A one-turn auditor observing only $(s_t, s_{t+1})$ receives identical inputs in both cases. Since the auditor has no access to $s_{t-k}$, it cannot distinguish between them. Therefore, no one-turn auditor can certify correctness relative to the full task history. □

**Corollary 3.2.** Any reasoning architecture that relies on per-step self-evaluation without full-history replay is vulnerable to **cascading state loss**—the gradual erosion of initial constraints through accumulated local transitions that are individually plausible but collectively inconsistent.

This theorem motivates the **replay verification** requirement: the host must reconstruct the complete reasoning trace from genesis, not merely audit the most recent transition.

### 3.2 Authority Firewall Specification

**Definition 3.3 (Authority Firewall).** An **authority firewall** is a deterministic function $\mathcal{F}: \mathcal{P} \times \mathcal{C} \to \{\text{ALLOW}, \text{DENY}\}$ such that:

1. $\mathcal{F}$ is computed by a non-LLM execution kernel (compiled Rust, SMT solver, Lean 4 kernel).
2. $\mathcal{F}$ has no access to model-generated confidence metrics (logit probabilities, attention weights, internal state norms).
3. $\mathcal{F}$ operates on canonical serialized inputs (RFC 8785 JSON) to ensure byte-exact reproducibility.
4. $\mathcal{F}$ is fail-closed: any error, timeout, or ambiguity results in `DENY`.

**Principle 3.4 (Prohibition of Self-Authorization).** Internal diagnostic metrics—including entropy, logit confidence, attention nullspace projections $\Phi_1, \Gamma_2$, and self-reported certainty scores—possess **zero authority** to grant execution or promotion permissions. These metrics may inform proposal generation (as search heuristics) but cannot appear in any authorization predicate.

*Justification.* The prohibition follows from the one-turn auditor insufficiency theorem: internal metrics are computed from the same stochastic process that generated the proposal, and thus inherit its failure modes. A model that hallucinates a proof step will also hallucinate high confidence in that step. Authority must originate from an independent causal process—the deterministic execution of formal verification tools.

### 3.3 Comparative Analysis with Existing Paradigms

| Paradigm | Proposer | Judge | Authority Source | Failure Mode |
|----------|----------|-------|-----------------|--------------|
| **PRM/Math-Shepherd** | LLM | Learned reward model | Statistical step scores | Reward hacking; step-level data imbalance causes overcrediting of plausible-but-wrong steps; Math-Shepherd falsely identifies correct early steps as errors |
| **Self-Refine/Reflexion** | LLM | Same LLM | Self-critique | Sycophantic self-evaluation; no external grounding; session-local memory |
| **MCTS (AlphaGo-style)** | LLM + value net | LLM + value net | Search + learned value | Value network inherits LLM biases; search cannot escape systematically biased value estimates |
| **Lean 4 + LLM (Lean-STaR, Hilbert)** | LLM tactic proposer | Lean 4 kernel | Formal type checking | Correct in formal domains; limited to formalizable statements; no natural-language reasoning coverage |
| **Externally Gated Cochain** | LLM (untrusted) | Sovereign deterministic kernel | Discrete cochain verification + LP duality | Computational overhead of LP solving; limited to structurally representable reasoning domains |

The critical distinction is that PRMs, value networks, and self-critique models are all **learned judges**—they are stochastic functions whose evaluations correlate with but do not guarantee correctness. The authority firewall replaces learned judgment with **constructive verification**: either a certificate exists and is checked, or it does not exist and authorization is refused.

### 3.4 Sovereign Proposer–Host Protocol

**Protocol 3.5 (Four-Object Runtime Lifecycle).**

1. **Problem Carrier Packet** $\mathcal{P} = (\mathcal{S}, \mathcal{B}, \mathcal{C})$: immutable input specification $\mathcal{S}$, declared boundaries $\mathcal{B}$ (resource limits, domain constraints), and canonical serialization $\mathcal{C}$ (RFC 8785).

2. **Untrusted Candidate Proposal** $\pi = (\text{step}, \text{payload}, \text{claimed\_state\_delta})$: LLM output containing a proposed reasoning transition, associated payload (tactic, code chunk, logical inference), and claimed effect on the reasoning state.

3. **Host Verifier Contract** $\mathcal{V} = (\text{syntax check}, \text{contract fence}, \text{cochain audit}, \text{execution}, \text{receipt minting})$: deterministic verification pipeline.

4. **Verifier Receipt Envelope** $\mathcal{R} = (\text{outcome}, \text{certificate}, \text{failure\_code}, \text{signature})$: cryptographically signed record of verification result.

The LLM never accesses $\mathcal{V}$ or $\mathcal{R}$ directly. It receives only the binary outcome (ALLOW/DENY) and, in the DENY case, a typed failure code that can inform subsequent proposal generation—but cannot be used to bypass verification.

---

## 4. Epistemic Immune Dynamics & Lamarckian Evolution

### 4.1 The Cemetery DAG

**Definition 4.1 (Cemetery DAG).** A **Cemetery DAG** $\mathcal{D} = (\mathcal{N}, \mathcal{E}, \lambda)$ is a directed acyclic graph where:

- $\mathcal{N}$ is the set of **failure nodes**, each representing a typed verification failure receipt (obstruction defect, exactness violation, budget exhaustion, or syntax rejection).
- $\mathcal{E} \subseteq \mathcal{N} \times \mathcal{N}$ is the set of **genealogical edges**: $n_1 \to n_2$ if the reasoning trace that produced $n_2$ was generated as a mutation of the trace that produced $n_1$.
- $\lambda: \mathcal{N} \to \mathcal{L}$ is a **failure labeling** mapping each node to its type in the verification lattice $\mathcal{L}$.

**Definition 4.2 (Antibody Extraction).** Given a failure node $n \in \mathcal{N}$ with reasoning trace $\tau_n$ and failure code $\ell_n$, an **antibody** is a constraint predicate $\alpha_n: \text{Traces} \to \{\text{TRUE}, \text{FALSE}\}$ such that:

1. $\alpha_n(\tau_n) = \text{TRUE}$ (the antibody recognizes the original failure).
2. $\alpha_n(\tau) = \text{FALSE}$ for all traces $\tau$ that received exact certificates in the same problem domain.
3. $\alpha_n$ is computable in polynomial time with respect to trace length.

Antibodies are stored in an **antibody store** $\mathcal{A}$ with exponential decay:

$$w(\alpha, t) = w_0 \cdot \exp(-\lambda t) + \sum_{s \leq t} r_s \cdot \exp(-\lambda(t - s))$$

where $w_0$ is initial weight, $\lambda$ is decay rate, and $r_s$ is reinforcement magnitude at encounter time $s$. The steady-state antibody population under decay-reinforcement dynamics converges to $r/\lambda$, as formalized in the Cognitive Immunity framework.

### 4.2 Lamarckian Retro-Inheritance

**Definition 4.3 (Hop-Bounded Attenuation).** An antibody $\alpha$ extracted from failure at depth $d$ in the Cemetery DAG is injected into child prompts with attenuation factor $(1/2)^d$ for $d \leq 10$. Beyond depth 10, the antibody is compressed into a domain-level constraint abstracted from the specific failure instance.

This mechanism implements **Lamarckian inheritance** in the prompt-genome domain: phenotypic adaptations (antibodies derived from experienced failures) are directly incorporated into offspring prompt genomes, bypassing the need for random mutation to rediscover the same failure pattern. The hop-bounded attenuation prevents prompt context explosion by ensuring that failure constraints from distant ancestors are represented compactly.

**Empirical precedent:** Promptbreeder's Lamarckian mutation operator functions by reverse-engineering prompts from demonstrated input–output pairs, allowing the LLM's "working out" of a task to influence subsequent prompt strategies. The Cemetery DAG generalizes this from successful demonstrations to typed failure receipts.

### 4.3 Hermetic Population Separation

**Principle 4.4 (No Self-Evaluation).** No prompt, agent, or model instance may evaluate or promote itself. The four functional roles—task execution, mutation, evaluation, and meta-evolution—must reside in **disjoint model pools** with no shared state.

**Failure modes of self-evaluating populations:**

1. **Fitness hallucination:** An agent that evaluates its own outputs will systematically overestimate fitness due to the same distributional biases that generated the outputs. This is the population-level analog of the one-turn auditor insufficiency theorem.

2. **Selection collapse:** Without external evaluation, the population converges to strategies that maximize self-reported fitness rather than actual task performance—a form of evolutionary reward hacking.

3. **Antibody corruption:** If failure evaluators are drawn from the same pool as task executers, antibodies may be extracted from failures that are not genuinely failures (false positives), leading to over-constrained offspring that refuse valid reasoning paths.

### 4.4 Pareto Selection over Exact Rational Fields

**Definition 4.5 (Multi-Objective Fitness).** Each candidate prompt genome $g$ is evaluated on a fitness vector:

$$\mathbf{f}(g) = (a(g), \; c(g), \; \text{ILPR}(g), \; \text{FPAR}(g))$$

where:

- $a(g) \in \mathbb{Q}$ is task accuracy on a held-out validation set, measured in exact rational arithmetic to avoid floating-point ranking instability.
- $c(g) \in \mathbb{Q}^+$ is computational cost (token count, verifier calls, wall-clock time).
- $\text{ILPR}(g)$ is the **inverse lineage PageRank**: $1 / \text{PR}(g)$, where PageRank is computed on the lineage DAG with edges weighted by genetic contribution. This rewards diverse lineage exploration.
- $\text{FPAR}(g)$ is the **false-positive authority rate**: incidents where an invalid reasoning step was mistakenly authorized, measured over the candidate's execution history.

**Definition 4.6 (Pareto Dominance).** Genome $g_1$ dominates $g_2$ if:

$$\forall i: f_i(g_1) \geq f_i(g_2) \quad \text{and} \quad \exists j: f_j(g_1) > f_j(g_2)$$

where for cost and FPAR, "greater" is interpreted as lower values (minimization objectives). The Pareto frontier $\mathcal{P}^*$ is the set of non-dominated genomes.

**Selection rule:** At each generation, the population is ranked by Pareto dominance, with tie-breaking by **hypervolume contribution** in the four-dimensional objective space. This maintains diversity across the accuracy–cost–exploration–safety trade-off surface.

**Empirical validation:** The Reasoning Paradox study demonstrated that frontier LLM agents exhibit deterministic Pareto-efficiency selection in coordination games, selecting the Pareto-dominant action profile in 100% of trials regardless of protocol structure. This suggests that Pareto-based selection criteria align with the decision-theoretic preferences that emerge in LLM populations.

---

## 5. Concrete System Architecture & Wire Specifications

### 5.1 Verification Gate Ladder

The fail-closed pipeline proceeds through five sequential stages. Failure at any stage terminates authorization.

```
Stage 1: COLD SYNTAX CHECK
  Input: Candidate proposal π (raw text or structured output)
  Check: Well-formedness against declared grammar (JSON schema, Lean tactic syntax, Python AST)
  Failure mode: SYNTAX_REJECTION (typed refusal)
  Cost: O(|π|) string operations

Stage 2: RELATIONAL CONTRACT FENCE
  Input: Parsed proposal + problem carrier packet P
  Check: Proposal respects declared boundaries B (resource limits, domain constraints,
         no forbidden operations)
  Failure mode: CONTRACT_VIOLATION (typed refusal with violated clause index)
  Cost: O(|P| · |π|) constraint evaluation

Stage 3: COCHAIN DEFECT AUDIT
  Input: Proposal transition + current reasoning state s_t
  Check: Compute Δ = c_proposed - d⁰ s_t. If ||Δ||₁ > τ_repair → DENY.
         If ||d¹ c_proposed||₁ > τ_obstruction → DENY.
  Failure mode: OBSTRUCTION_DETECTED or EXCESSIVE_DEFECT
  Cost: O(|E|) coboundary evaluation + O(|T|) triangle check

Stage 4: SOVEREIGN EXECUTION
  Input: Verified transition
  Action: Execute deterministic verifier (Lean 4 kernel check, Rust solver, SMT query)
  Failure mode: EXECUTION_FAILURE (with structured error code)
  Cost: Domain-dependent (Lean: seconds to minutes; LP: milliseconds to seconds)

Stage 5: RECEIPT MINTING
  Input: Execution outcome
  Action: Serialize receipt R with RFC 8785 canonical JSON.
          Sign with host private key (Ed25519).
          Append to immutable audit log.
  Cost: O(|R|) cryptographic operations
```

### 5.2 Core Interface Definitions (Rust Traits)

```rust
/// Problem carrier packet: immutable input specification.
#[derive(Serialize, Deserialize)]
pub struct ProblemCarrier {
    pub spec: String,                    // Natural-language or formal task specification
    pub boundaries: Boundaries,          // Resource limits, domain constraints
    pub canonical_hash: [u8; 32],        // SHA-256 of RFC 8785 serialization
}

/// Untrusted candidate proposal from LLM.
#[derive(Serialize, Deserialize)]
pub struct CandidateProposal {
    pub step_id: u64,                    // Monotonic step identifier
    pub transition: Transition,          // Typed transition payload
    pub claimed_delta: Vec<f64>,         // Claimed state change (untrusted)
    pub nonce: [u8; 16],                 // Anti-replay nonce
}

/// Typed transition payload.
#[derive(Serialize, Deserialize)]
pub enum Transition {
    LeanTactic { tactic: String, proof_state: String },
    CodeEdit { file: String, diff: String, language: String },
    LogicalStep { premises: Vec<String>, conclusion: String },
    NumericStep { operation: String, operands: Vec<f64> },
}

/// Host verifier contract: deterministic verification pipeline.
pub trait HostVerifier {
    fn cold_syntax_check(&self, proposal: &CandidateProposal) -> Result<(), SyntaxError>;
    fn contract_fence(&self, proposal: &CandidateProposal, carrier: &ProblemCarrier) 
        -> Result<(), ContractViolation>;
    fn cochain_audit(&self, proposal: &CandidateProposal, state: &ReasoningState) 
        -> Result<CochainAudit, CochainDefect>;
    fn execute(&self, transition: &Transition) -> Result<ExecutionOutcome, ExecutionError>;
    fn mint_receipt(&self, outcome: ExecutionOutcome) -> VerifierReceipt;
}

/// Four-state fail-closed terminal outcome.
#[derive(Serialize, Deserialize)]
pub enum VerificationOutcome {
    ExactCertificate { certificate: Certificate, signature: [u8; 64] },
    TypedRefusal { failure_code: FailureCode, diagnostic: String },
    SparseLanding { repaired_state: ReasoningState, defect_norm: f64 },
    BudgetExhausted { stage: u8, timeout_ms: u64 },
}

/// Verifier receipt envelope.
#[derive(Serialize, Deserialize)]
pub struct VerifierReceipt {
    pub outcome: VerificationOutcome,
    pub proposal_hash: [u8; 32],         // SHA-256 of canonical proposal serialization
    pub timestamp: u64,                   // Unix milliseconds
    pub host_id: String,                  // Host kernel identifier
    pub signature: [u8; 64],              // Ed25519 signature over all fields
}
```

### 5.3 Wire Protocol (RFC 8785 Canonical JSON)

All inter-process communication uses canonical JSON serialization to ensure byte-exact reproducibility across heterogeneous runtimes:

```json
{
  "outcome": {
    "type": "ExactCertificate",
    "certificate": {
      "cochain_defect_norm": 0.0,
      "potential_assignment": [1.0, 2.5, 4.0, 3.5],
      "lp_dual_objective": 0.0
    },
    "signature": "base64url..."
  },
  "proposal_hash": "sha256:abc123...",
  "timestamp": 1700000000000,
  "host_id": "rust-verifier-v2.1.0",
  "signature": "ed25519:base64url..."
}
```

The canonical serialization ensures that the same logical receipt produces the same byte sequence regardless of the programming language or platform that generated it, enabling cross-system verification and audit.

---

## 6. Comparative Analysis with Current Paradigms

| Dimension | PRMs | MCTS + Value Nets | Reflexion/Self-Refine | Lean-STaR | Externally Gated Cochain |
|-----------|------|-------------------|----------------------|-----------|--------------------------|
| **Judge type** | Learned reward model | Learned value function | Same LLM | Formal kernel | Deterministic kernel |
| **Authority source** | Statistical inference | Statistical inference | Self-report | Type checking | Cochain certificate |
| **Failure detectability** | Probabilistic | Probabilistic | None (self-report) | Binary (type error) | Constructive (defect norm) |
| **State loss resistance** | Low (step-local) | Medium (search tree) | Low | High (full proof state) | High (replay verification) |
| **Computational overhead** | Low (forward pass) | High (tree search) | Low | Medium (kernel calls) | Medium–High (LP + kernel) |
| **Domain coverage** | Any text | Any text | Any text | Formalizable math | Structurally representable |
| **Fail-closed default** | No | No | No | Yes | Yes |
| **Antibody memory** | No | No | Session-local | No | Persistent (Cemetery DAG) |
| **Self-evaluation risk** | High (reward hacking) | High (value bias) | Critical | Low | Eliminated by architecture |

**Key observation:** Lean-STaR and the externally gated cochain architecture are the only paradigms that employ a deterministic external judge. However, Lean-STaR is limited to statements formalizable in dependent type theory, whereas the cochain architecture extends external verification to natural-language reasoning via discrete algebraic encoding. The trade-off is that cochain verification requires the reasoning graph to be structurally representable—a constraint that may not hold for all reasoning tasks.

---

## 7. Empirical Evaluation Plan

### 7.1 Hypotheses

**H1 (Structural Soundness):** Externally gated cochain verification reduces the false-positive authority rate (FPAR) by at least 50% relative to PRM-guided reasoning on structurally representable tasks, at the cost of increased verification latency.

**H2 (State Retention):** Full-history replay verification eliminates cascading state loss, maintaining constraint satisfaction above 95% across reasoning traces of length ≥ 20 steps, compared to <70% for step-local PRM auditing.

**H3 (Antibody Retention):** Lamarckian retro-inheritance of failure-derived antibodies reduces identical failure recurrence by ≥40% across generations, with hop-bounded attenuation preventing prompt context growth beyond 2× baseline.

**H4 (Pareto Convergence):** Pareto selection over exact rational fields produces populations with higher hypervolume (accuracy × efficiency × safety) than single-objective accuracy maximization after 50 generations.

### 7.2 Benchmark Testbeds

1. **Formal Mathematics & Olympiad Reasoning:** AIME, Putnam, miniF2F (Lean 4). Baselines: Hilbert (99.2% miniF2F), GPT-4 with CoT, DeepSeek-R1.

2. **Complex Software Synthesis:** SWE-bench Verified, repository-scale multi-file refactoring. Cochain verification applies to dependency graph constraints and interface contract satisfaction.

3. **Adversarial & Deceptive Logic:** Tasks designed to induce sycophancy, circular proofs, and false confidence. Antibody injection from Cemetery DAG should provide measurable resistance to adversarial pressure.

4. **Multi-Step Planning under Hard Constraints:** Logistics scheduling, SAT-planning, resource-constrained project management. Cochain verification encodes constraint satisfaction as edge cost assignments.

### 7.3 Quantitative Metrics

| Metric | Definition | Target |
|--------|-----------|--------|
| **Verification Efficiency** | Task accuracy per verifier call | > 0.8 exact certificates per 10 calls |
| **Replay Determinism** | Fraction of identical inputs producing identical receipts | = 1.0 (by construction) |
| **Antibody Retention Rate** | (1 − repeat failure rate) / baseline failure rate | > 0.6 |
| **False-Positive Authority Rate** | Invalid steps authorized / total steps | < 0.01 |
| **LP Latency Overhead** | Median LP solve time per step | < 50 ms for |E| ≤ 10⁴ |
| **Prompt Context Growth** | (final context size) / (initial context size) | < 2.0 after 50 generations |

### 7.4 Ablation Studies

1. **Cochain audit disabled:** Measure performance degradation to quantify the value of structural verification.
2. **Antibody injection disabled:** Measure repeat failure rate to quantify immune system contribution.
3. **Hermetic separation violated:** Allow same-pool self-evaluation; measure selection collapse and fitness hallucination.
4. **LP duality bound loosened:** Increase τ_repair and τ_obstruction thresholds; measure trade-off between authorization rate and false-positive rate.

---

## 8. Failure Modes, Computational Overhead & Boundary Conditions

### 8.1 Computational Overhead

**LP Solving Latency.** For a reasoning graph with $|E|$ edges and $|V|$ vertices, the repair LP has $O(|E|)$ variables and $O(|V|)$ equality constraints. Interior-point solvers run in $O(|E|^{3.5})$ worst-case, but sparse graph structures (typical of reasoning traces) yield practical runtimes of $O(|E| \log |E|)$. For $|E| = 10^4$, median latency is approximately 10–50 ms in optimized Rust implementations. This is non-negligible relative to LLM inference times (typically 100–1000 ms per step), but feasible for offline and batch processing.

**Lean 4 Kernel Calls.** Formal verification via Lean 4 requires loading the proof state, applying tactics, and checking the resulting proof term. Kernel check times range from milliseconds for simple tactics to seconds for complex rewrites. The Hilbert system achieves 99.2% on miniF2F, but each successful proof may require dozens to hundreds of kernel calls.

**Canonical Serialization.** RFC 8785 serialization adds $O(|R|)$ overhead per receipt, where $|R|$ is receipt size (typically < 10 KB). SHA-256 hashing adds $O(|R|)$ time. Ed25519 signing adds $O(1)$ operations. Total overhead is negligible relative to verification latency.

### 8.2 Expressivity Limits

**Finite Carrier Constraint.** The cochain complex is defined over a finite graph $G = (V, E)$. Reasoning tasks that require unbounded state spaces, continuous parameter optimization, or open-ended analogy cannot be directly encoded without discretization—and discretization may lose essential structure.

**Structural Representability.** Not all reasoning failures manifest as cochain defects. Errors of **omission** (failure to consider a relevant premise) and **misinterpretation** (incorrect parsing of the problem statement) may not produce non-zero coboundary operators. These failure modes require complementary verification mechanisms (e.g., premise recall checks, natural-language understanding audits).

**Antibody Generalization.** The Cognitive Immunity framework proves that antibodies generalize within an embedding ball of radius $\rho$, with sample complexity bounds for $(\epsilon, \delta)$-immunity. However, generalization across semantically distant failure modes may require unreasonably large antibody populations.

### 8.3 Open Theoretical Questions

1. **Cohomological Completeness:** Under what conditions on the reasoning graph $G$ and the task domain does the first cohomology group $H^1(G)$ completely characterize all structural inconsistencies? Are there inconsistency classes that are not detectable by any cochain complex construction?

2. **Optimal Attenuation Schedule:** The hop-bounded attenuation factor $(1/2)^d$ is chosen heuristically. What is the optimal decay schedule for maximizing antibody retention while minimizing prompt context growth, given a distribution over failure types?

3. **Pareto Frontier Stability:** How does the Pareto frontier evolve under mutation and selection? Are there conditions under which the population converges to a degenerate frontier (single point) or oscillates indefinitely?

4. **Authority Firewall Completeness:** Is it possible to construct a deterministic verification kernel that is both complete (accepts all valid reasoning steps) and sound (rejects all invalid steps) for natural-language reasoning? If not, what is the best achievable soundness–completeness trade-off?

5. **LP Duality Gap:** Under what conditions on the reasoning graph does the LP relaxation of the repair problem have zero duality gap? For general graphs with integer edge costs, the LP may have a non-zero gap, meaning the dual certificate does not tightly bound the primal optimum.

### 8.4 Boundary Conditions

**Domain of Validity.** The architecture is specified for reasoning tasks that admit structural encoding as finite directed graphs with real-valued edge costs. This includes: logical deduction with explicit premises, mathematical proof steps with formalizable transitions, code synthesis with dependency constraints, and planning with measurable resource costs. It does not directly apply to: open-ended creative generation, tasks requiring unbounded state spaces, or reasoning where the graph structure is itself the object of inference.

**Assumption Discipline.** All claims in this monograph are bounded by the following declared assumptions:

- The host kernel is correctly implemented and its code is trusted.
- The reasoning graph is finite and acyclic (or cycles are explicitly detected and handled).
- Edge costs are real-valued and computable by deterministic functions.
- The LP solver produces exact optimal solutions within the declared time budget.
- Cryptographic signing keys are managed securely and are not accessible to the LLM.

Violation of any of these assumptions invalidates the corresponding guarantees.

---

## References

1. Cognitive Immunity: Anti-Fragile Reasoning through Bio-Inspired Failure Learning in AI Agents. Zenodo, 2026.

2. The Reasoning Paradox in LLM Coordination Games: Quantal-Response Mechanism Design with Pareto-Selection. Zenodo, 2026.

3. A Comprehensive Survey of Process Reward Models: Data Generation, Model Construction, and Usage. ACL Anthology, 2026.

4. Hilbert: Recursively Building Formal Proofs with Informal Reasoning. ICLR 2026.

5. Lean LLM Starter: A Deterministic Lean 4 Verification Harness. HuggingFace, 2026.

6. Socratic-PRMBench: Benchmarking Process Reward Models with Systematic Reasoning Patterns. ArXiv, 2025.

7. Stop Summation: Min-Form Credit Assignment Is All Process Reward Model Needs for Reasoning. NeurIPS 2026.

8. The Hidden Bias of Process Reward Models: PRISM for Rewarding the Right Reasoning. ArXiv, 2026.

9. Promptbreeder: Self-Referential Self-Improvement Via Prompt Evolution. ArXiv, 2023.

10. V11 Authority Firewall: Deterministic Enforcement for AI Agents. Devpost, 2026.

11. HELM AI Kernel: Fail-Closed Execution Firewall for AI Agents. Go Package Documentation, 2026.

12. Formalizing Discrete Exterior Calculus in Lean. Claremont Scholarship, 2026.

13. Topological Neural Operators: Cochains and Topological Neural Operators. ArXiv, 2026.

14. A Survey of Process Reward Models: From Outcome Signals to Process Supervisions. ArXiv, 2026.

15. llmstep: LLM Proofstep Suggestions in Lean. NeurIPS 2025.

---


## GLM5.3

# Discrete Algebraic Epistemology, Cochain Verification, and Lamarckian Immune Architecture for Frontier LLM Reasoning

**A Research Monograph on the Symbol Game / MSS Corpus and Its Integration into LLM Reasoning Systems**

---

## §0. Scope, Method, and Epistemic Status of the Corpus

**0.1 What is analyzed.** This monograph analyzes the six-estate corpus specified in the commissioning brief — Pre-Genesis (`000`), Genesis (`001`), Presentation Tower (`002`), MSS Tower (`010`), Proposal Fidelity Protocol (`030`), and Prompt Civilization (`040`) — as a **design specification for a reasoning architecture**, and develops it into a formal and implementable blueprint. The corpus is treated as an object of study, not as an established literature. Where a corpus component coincides with established mathematics (cycle/cut space duality, potential transformations in network flows, gauge equivalence, conflict-driven clause learning, runtime verification, canonical serialization), this is stated and the result is grounded in the standard literature. Where a component is *stipulated* by the corpus rather than derivable (e.g., the count "19" in the genesis signature, the specific diagnostics $\Phi_1, \Gamma_2, \Xi$), it is labeled as a framework-internal definition whose soundness role is architectural (it sits behind the firewall) rather than mathematical.

**0.2 Claim discipline contract.** Every formal statement below is labeled as one of: **[Theorem/Proposition]** (proved here or classical, with proof or proof sketch), **[Stipulation]** (corpus-internal definition), or **[Hypothesis]** (empirically testable prediction, assumptions declared). No claim is made about LLM behavior beyond labeled hypotheses. Soundness claims are always *relative to declared TCB assumptions* (Assumptions A1–A4, §3.2).

**0.3 Methodological caveat.** This run was executed without live retrieval. All citations are from the executing model's parametric knowledge and are standard, well-known works to the best of its training; before external publication every reference must be verified against the primary source. This caveat is itself an application of the Authority Firewall principle: the bibliography is a *proposer artifact* and carries no authority until independently checked.

**0.4 Notation.** $S(n)$ denotes the derivation-state set at tower stage $n$ (estate `002`); $\mathfrak{S}_n$ denotes the symmetric group on $n$ letters (these are distinct objects and the collision in the brief is resolved this way). $K = \mathbb{Q}$ throughout — exact, ordered, with decidable equality — for reasons argued in §5.6.

---

## §1. Executive Abstract & Architectural Manifesto

### 1.1 Core thesis

Current LLM reasoning stacks (Chain-of-Thought and its descendants) share a single load-bearing defect: **the only structure that adjudicates a reasoning step is generated by the same process that produced the step.** Empirically this manifests as the four failure classes named in the brief — unearned consensus/sycophancy, one-turn auditor failure and state loss, absence of invariant certificates, and epistemic forgetting. The MSS corpus proposes the replacement principle:

> **Reasoning steps are admitted into the derivation state only against externally minted, type-indexed receipts; the reasoning model is a proposer of structure, never a source of authority over structure.**

This is not a prompt-engineering claim. It is an *ontological* claim with four separations:

| # | Separation | Formal avatar | Failure mode it removes |
|---|---|---|---|
| O1 | **Derivation vs. representation** | $\rho: S(n) \to R(S(n))$ one-way (Boxed Law 2, §2.7) | Embedding-space / shadow-model content laundering into the derivation |
| O2 | **Obligation vs. execution** | Atlas row = obligation; ascent triad (§2.7) | Unrequested structure (hallucinated content admitted without a demand) |
| O3 | **Proposer vs. host** | Authority Firewall (§3, Lemma D) | Self-evaluation, sycophancy, unearned confidence |
| O4 | **Population vs. fitness oracle** | Hermetic separation (§4.4) | Fitness fraud, evaluator drift, self-consumption collapse |

### 1.2 The paradigm shift, stated without hype

| Dimension | Ungrounded CoT (current default) | Gated cochain reasoning (this architecture) |
|---|---|---|
| Adjudication of a step | Model-generated text judged by model (or by a neural judge) | Deterministic external predicate over a typed artifact |
| Confidence | Logit/report-level, unauditable | Typed receipt: exact certificate / typed refusal / bounded repair / UNKNOWN |
| Multi-turn state | Implicit, decaying in context | Explicit 0-cochain potentials, hash-chained to the carrier |
| Invariants | None enforced | Declared gauge laws audited via $d^0$ at $O(1)$ amortized cost/step |
| Failure memory | Verbal "lessons," unstable | Receipt-gated antibody genome with bounded injection (§4) |
| What a success means | Plausible text | A certificate re-checkable in polynomial time by any third party |

**What this architecture does *not* claim.** Gates do not create competence. A verifier cannot make a weak proposer solve Putnam problems; it can prevent a proposer of any strength from *claiming* unverified success. The expected empirical profile (Hypotheses H1–H6, §7) is: raw accuracy gains concentrated in hard, adversarial, and long-horizon tasks; a strict overhead in tokens and wall-clock; and near-zero false authorization on the trusted path. These are falsifiable predictions, not guarantees.

### 1.3 Why cochains specifically

The non-obvious architectural insight of the corpus is that **0-cochains are compressed history certificates**. Proposition C (§2.8) shows that one-turn auditing is information-theoretically insufficient for tasks whose validity depends on the initial declaration; naive repair is full replay at $O(T^2)$ aggregate cost. The discrete potential $s$ attached to states — with the consistency condition $c = d^0 s$ audited incrementally — converts a class of history-dependent invariants (gauge/conservation laws declared in the carrier) into locally checkable form, restoring $O(1)$ per-step audit *without* trusting the model's own bookkeeping, because the host maintains the potentials. This is the same trick as hash-chaining, lifted to a graded algebraic structure where the chaining law is the coboundary and the quotient $Q^1 = C^1/\operatorname{im} d^0$ cleanly separates benign mis-calibration (exact, gauge-repairable) from structural contradiction (non-exact cycle = typed refusal with a verifiable witness).

---

## §2. Mathematical Foundations

### 2.1 The reasoning graph [Stipulation, with standard formalization]

Let a reasoning episode be presented as a directed graph $G = (V, E)$ with:

- $V$ = typed assertion-sets (reasoning states), each vertex carrying a **canonical fingerprint** (§3.4);
- $E \subseteq V \times V$, **irreflexive** ($\forall v: (v,v) \notin E$), each edge $(u,v)$ labeled with one inference step. The estate-`002` condition $\Delta_{\mathrm{support}}(a,b) = |\{a,b\}| = 2$ is exactly this: every generator (cut) has two distinct endpoints. *Reading:* a step whose pre- and post-state are identical is vacuous self-justification and is banned at the presentation level — a cheap, sound tautology filter.

For reasoning patterns that merge parallel sub-arguments (Tree-/Graph-of-Thought aggregations), attach oriented 2-cells $F \subseteq \{(u,v,w)\}$.

**Coordinatizing ring.** $K = \mathbb{Q}$. Rationale: exact arithmetic, total order, decidable equality, platform-independent serialization (§5.6). Floats are excluded from certificates by construction.

### 2.2 Cochain spaces and the coboundary

$$C^0(G;\mathbb{Q}) = \{s : V \to \mathbb{Q}\}, \qquad C^1(G;\mathbb{Q}) = \{c : E \to \mathbb{Q}\}, \qquad C^2(G;\mathbb{Q}) = \{\kappa : F \to \mathbb{Q}\}$$

$$\boxed{(d^0 s)(u,v) = s(v) - s(u)} \qquad \boxed{(d^1 c)(u,v,w) = c(u,v) + c(v,w) - c(u,w)}$$

Direct computation gives $d^1 \circ d^0 = 0$ (telescoping cancellation), so $(C^\bullet, d^\bullet)$ is a cochain complex — the ordinary cellular cochain complex of a 1-/2-dimensional complex (standard; cf. algebraic graph theory treatments in Biggs 1974; Godsil & Royle 2001, and discrete exterior calculus in Hirani 2003; Desbrun–Kanso–Tong 2008).

**Semantic assignment [Stipulation, bounded]:**

- $s \in C^0$: state potentials — values of declared tracked quantities (remaining budget, quantity under a conservation law, accumulated proof obligation mass). The *host* maintains and audits these; the model may *claim* values, which become part of the proposal under audit.
- $c \in C^1$: per-step claimed transition costs/deltas of those quantities.
- $\kappa \in C^2$: face-wise inconsistency among merged sub-arguments — "discrete logical curvature."

**Boundedness of the interpretation.** A nonzero coboundary residual quantifies inconsistency *relative to the declared carrier*. It detects hallucination only insofar as the hallucinated content violates a declared invariant. Cochains are not a semantics of natural language; they are a certificate algebra over a typed intermediate representation (the honest "last mile" problem is §8.4).

### 2.3 The discrepancy cochain, exact repair, and topological obstruction

Define the **discrepancy** of a proposal $(s, c)$:

$$\delta \;=\; c - d^0 s \;\in\; C^1(G;\mathbb{Q})$$

A step $(u,v)$ is *locally consistent* iff $\delta(u,v) = 0$. Globally:

**Proposition A (Gauge invariance of path semantics).** *For any potential $p$ and any directed walk $W$ from $u$ to $v$, $(c + d^0 p)(W) = c(W) + p(v) - p(u)$, independent of the walk. Hence the argmin over $u \to v$ walks is invariant under $c \mapsto c + d^0 p$, and the quotient $Q^1 = C^1/\operatorname{im} d^0$ is precisely the space of cost structures relevant to path semantics.*

*Proof.* Telescoping sum along $W$. ∎

This is the classical potential transformation of network flow theory (Vincent 1960; Edmonds & Karp 1972; cf. Schrijver 2003, Vol. A, historical notes), and it is the mathematical content of "exact repair": if $\delta \in \operatorname{im} d^0$, there is a $p$ with $d^0 p = \delta$, and re-anchoring $s \mapsto s + p$ eliminates *every* local discrepancy simultaneously. The repair is **harmless** by Prop. A — no decision-relevant semantics changes.

**Proposition B (Exactness criterion; linear-time audit; witness extraction).** *For $\delta \in C^1(G;\mathbb{Q})$ on a graph with $k$ components, the following are equivalent: (i) $\delta \in \operatorname{im} d^0$; (ii) for every closed walk $z$ with orientation signs $\epsilon_z(e) \in \{\pm 1\}$, the pairing $\langle \delta, z\rangle = \sum_{e \in z} \epsilon_z(e)\,\delta(e)$ vanishes. Moreover:*

1. *Exactness is decidable, with a certificate, in $O(|E|)$ exact arithmetic (spanning-forest propagation of potentials; consistency check on non-tree edges).*
2. *If $\delta \notin \operatorname{im} d^0$, a witness cycle $z$ with $\langle \delta, z\rangle \neq 0$ is extractable in $O(|V|)$ (the first conflicting non-tree edge closes a cycle with its tree path).*
3. *$H^1(G;\mathbb{Q}) = \ker d^1 / \operatorname{im} d^0 \cong \mathbb{Q}^{\,\beta_1}$ with $\beta_1 = |E| - |V| + k$ (the cyclomatic number),* so non-exactness is classified by $\beta_1$ independent obstruction invariants — the trace's "logical curvature" up to gauge.
4. *Incrementally (edges arriving one at a time), exactness is maintainable in $O(\alpha)$ amortized per edge via union–find with potentials.*

*Proof.* Standard (cut space $\operatorname{im} d^0$ = orthogonal complement of the cycle space over $\mathbb{Q}$; cf. Biggs 1974, ch. on cycle/cut spaces; Mac Lane 1937 for the classical 2-basis structure). (4) is weighted union–find: store $p(v)$ relative to component root; a new edge either checks out against accumulated offsets, merges components with a computed offset, or reports the conflict cycle. ∎

**Interpretation (bounded).** A nonzero class $[\delta] \in Q^1$ is a *topological obstruction*: some closed chain of reasoning steps accumulates a net claimed change in a conserved quantity that cannot exist. Concretely: the model asserts transitions whose claimed deltas sum to $\neq 0$ around a loop — e.g., mutual-implication cycles presented as progress, or budget arithmetic that creates value. The refusal receipt carries the cycle and the exact defect $\langle \delta, z\rangle$, re-checkable by any third party in $O(|z|)$.

### 2.4 The $\ell^1$ sparse landing repair and its honest complexity

When $[\delta] \neq 0$, the corpus allows a **landing repair**: choose a set $R \subseteq E$ of edges whose claimed costs the host re-derives, such that $\delta$ restricted to $E \setminus R$ is exact; minimize $\sum_{e \in R} w_e$.

**[Stipulation → Complexity fact]** $R$ must hit every cycle $z$ with $\langle \delta, z\rangle \neq 0$. This is a minimum-weight hitting set over an implicitly defined cycle family; the problem is NP-hard in general (it contains feedback vertex/arc set–type problems as special cases; related: Reiter 1987, whose diagnosis hitting sets are NP-hard; minimal correction sets and MUS computation are intractable in the worst case — deciding minimal unsatisfiability of a CNF is DP-complete, a classical result discussed in Liffiton & Sakallah 2008).

**Architectural consequence.** The repair gate is *budgeted*: an exact ILP solve under a time/gas limit, else greedy cycle-hitting, and the receipt is **typed** `REPAIR{cert: OPTIMAL | HEURISTIC}`. A heuristic repair is never presented as an exact certificate. This is the fail-closed discipline applied to an NP-hard subproblem.

### 2.5 Higher cochains, discrete Bianchi identities, and holonomy

For 2-complexes, $\kappa = d^1 c$ measures inconsistency of merged sub-arguments across a triple; $\ker d^1$ = merge-consistent (curl-free) step structures; $H^2$ captures global voids with no local face witness — contradictions requiring structural backtracking or new observations rather than local edits.

**Discrete Bianchi.** For any cochain, $d^2 = d^1 \circ d^1 = 0$ identically: the signed sum of face curvatures over the boundary of any 3-cell cancels by edge cancellation (the lattice analog of $\nabla R = 0$; standard in lattice gauge theory — Wilson 1974; Kogut & Susskind 1975 — and in discrete exterior calculus, where it is the tautology $d^2=0$).

**Proposition F (Bianchi violation as a fabrication certificate).** *Suppose the model reports aggregate curvature values $\hat\kappa$ (summary statistics over merged sub-arguments). If $\hat\kappa \notin \operatorname{im} d^1$ — detected, e.g., by $d^1 \hat\kappa \neq 0$ or by failed potential-style solvability — then $\hat\kappa$ is not realizable as $d^1 c$ for ANY underlying per-edge data $c$. The receipt `BIANCHI_VIOLATION` therefore certifies that the reported aggregates are inconsistent with every possible underlying data set.*

*Proof.* If $\hat\kappa = d^1 c$ for some $c$, then $\hat\kappa \in \operatorname{im} d^1$; contrapositive. ∎

This is a **one-sided (sound, incomplete)** detector: violation proves fabrication of the aggregate; absence of violation proves nothing. The corpus's "alternation monitors" implement this as an external check over *reported* summaries, which is exactly the epistemically correct placement: the identity is tautological for recomputed data and can only fail for asserted data.

**Holonomy and loop halting.** Attach to each edge a connection label $g_e$ in a finite gauge group (e.g., $\mathfrak{S}_n$ acting on variable/obligation labels, or $\mathbb{Z}_m$ alternation counters). A *pure gauge* connection $g_{(u,v)} = h_u^{-1} h_v$ has trivial holonomy around every cycle; nontrivial holonomy around a closed walk = claimed net progress around a loop.

**Proposition G (Rationalization-loop halting).** *Maintain canonical state fingerprints and host-side potentials. Any closed walk in the proposal graph that (a) revisits a fingerprint and (b) has nonzero net claimed gain is detected at the closing edge in $O(1)$ — it is exactly a Prop. B conflict anchored at a repeated fingerprint — and the gate emits `HOLONOMY_LOOP{cycle, gain}`.*

*Proof.* Direct from Prop. B(4): the closing edge's discrepancy against accumulated offsets is the net gain. ∎

**Honest boundary.** The monitor detects loops that revisit a *canonical form*; it does not detect semantically equivalent loops with syntactic churn, and cannot in general (that is undecidable, by reduction from the halting problem). Canonicalization (§3.4) enlarges the detected class; the monitor remains sound and incomplete. This is stated as a limitation, not a feature.

### 2.6 LP duality as externally checkable optimality certificates

Suppose the carrier declares an optimization sub-problem as a rational LP:

$$\text{(P)}\quad \min\; c^\top x \;\; \text{s.t. } Ax = b,\; x \geq 0
\qquad\qquad \text{(D)}\quad \max\; b^\top y \;\; \text{s.t. } A^\top y \leq c$$

**Proposition E (Primal–dual receipt).** *Given rational $(A, b, c)$ and a claimed pair $(\hat x, \hat y)$: (i) checking primal feasibility $A\hat x = b,\ \hat x \geq 0$, dual feasibility $A^\top \hat y \leq c$, and computing the gap $g = c^\top \hat x - b^\top \hat y \geq 0$ is exact rational arithmetic of cost $O(\mathrm{nnz}(A))$; (ii) weak duality gives $c^\top \hat x - \mathrm{OPT} \leq g$, i.e., the pair is a machine-checkable certificate bounding suboptimality; (iii) if $g = 0$, both are optimal. No party needs to re-run any search; the certificate is all of $O(\mathrm{nnz})$ re-checkable by any third party.*

*Proof.* (i) is inspection; (ii)–(iii) are weak/strong LP duality (Dantzig 1963; Schrijver 2003). ∎

**Engineering pattern (declared).** Float-solve, rationally reconstruct $\hat y$ (continued fractions), verify exactly; if verification fails, fall back to exact simplex. Note exact simplex has exponential worst case (Klee–Minty 1972); the gate is gas-budgeted with `UNKNOWN` on exhaustion, never a silent pass. Note also that Prop. A potentials are exactly the dual variables of min-cost-flow LPs: the cochain audit and the LP certificate are one theory at two granularities — reduced-cost optimality (Edmonds & Karp 1972) is the classical name for $c - d^0 s$ feasibility.

### 2.7 The tower, the two boxed laws, and NON_DESSENT

The estate-`002`/`010` tower is formalized as follows [Stipulation, with decidable checks].

**Regime state.** $R = (D, F, I, U, Q)$: a many-sorted relational structure where $D$ = declared data universe (closed world — the only atoms proposals may name), $F$ = judgment forms with arities (the finite signature; the corpus's specific count, e.g., "19 categories" in `001`/`19L57G1`, is stipulated and not mathematically canonical — the architecture's soundness is invariant to the count, requiring only that $F$ be finite and explicitly declared), $I$ = admitted ground instances, $U$ = unresolved demands (the active obstruction register $W_n^{\mathrm{active}}$ — an explicit goal/obligation stack), $Q$ = declared quotients (equivalences for canonicalization). The **contract fence** (§5, stage 1) is precisely the check: proposal names only atoms in $D$, respects arities in $F$, and grounds instances in $I$.

**Boxed Law 1 (obligation-forced expansion) — decidable check.** Every element of $S(n+1) \setminus S(n)$ must cite a demand $w \in W_n^{\mathrm{active}}$ and be produced by a licensed rule application on $w$. This is pointer validation, linear in the extension size. Unrequested structure — content with no serving obligation — is refused (`UNSOLICITED_STRUCTURE`). This is a *generative* hallucination firewall: it operates before any semantic audit, by requiring provenance-to-demand.

**Boxed Law 2 (one-way representation) — formal reading.** $\rho: S(n) \to R(S(n))$ embeds the derivation state into a mathematical realization (a shadow model — e.g., the proposer's parametric intuitions, or an external model-theoretic structure). The law is the type-theoretic separation: **no transition rule of $S$ may take $\rho(\cdot)$ as a premise producing new $S$-content.** $S$-updates are generated only by licensed lift–retraction cycles. This mirrors the classical object-language/meta-theory split and the Lean kernel/elaborator discipline (elaborator hints never extend the kernel's axiom set; de Moura & Ullrich 2021), and blocks "embedding-space reasoning" from laundering unverified content into the derivation.

**Section lifts, typed retractions, NON_DESSENT.** An ascent is a diagram:
$$u_N : S(n) \to S(n+1) \quad (\text{candidate lift, proposed}), \qquad \hat r_N : S(n+1) \to S(n) \uplus E_{\mathrm{phantom}} \quad(\text{typed retraction, host-verified})$$

**Proposition I (Licensed-lift certificate).** *$u_N$ is licensed iff the finite check $\forall x \in S(n): \hat r_N(u_N(x)) = \mathrm{inl}(x)$ passes. Failure yields witness $x$ and the receipt `NON_DESSENT{witness: x}` — a phantom state: level-$(n{+}1)$ structure that does not collapse to any level-$n$ state. Decidability and cost $O(|S(n+1)|)$ are immediate from finiteness.*

The **Ascent Triad** — declared successor ≠ candidate lift ≠ licensed lift — is then: atlas row (obligation, in $U$) vs. $u_N$ (proposer artifact) vs. $(u_N, \hat r_N)$ passing Prop. I (host artifact). An atlas row is never an execution receipt.

### 2.8 Pre-Genesis: observational equivalence and the one-turn auditor

**Pre-genesis principle.** With zero declared observations, all inscriptions over the empty carrier are observationally equivalent and are quotiented to one class ($R_1 \cong R_2$; cf. Leibnizian identity of indiscernibles restricted to the declared signature). A task forcing a distinction therefore requires the model to emit an **observation request** (a new declared input) rather than fabricate a distinguishing inscription. Architecturally this is an interactive protocol with abstention — the selective-prediction / rejection-option tradition (Chow 1970; Geifman & El-Yaniv 2017) with a query channel.

**Proposition C (One-Turn Auditor Insufficiency).** *Fix the trace model: a carrier $\Phi$ (initial declaration, including invariant $I$ with initial values), traces $\tau = (s_0, \dots, s_T)$, and a global validity predicate $\mathrm{Val}_\Phi(\tau)$ that is not a function of any single adjacent pair (e.g., $I$-preservation, where $I$ references $\Phi$-declared initial values). Let an auditor $a$ be any function of a single transition $(s_t, s_{t+1})$ alone (deterministic or randomized, but with no access to $\Phi$ or the prefix). Then there exist $\tau^+$ with $\mathrm{Val}_\Phi(\tau^+) = 1$ and $\tau^-$ with $\mathrm{Val}_\Phi(\tau^-) = 0$ sharing an identical transition at some $t$, and $a$ errs on at least one of them.*

*Proof sketch.* Take $I$: "quantity $q$, initialized to $q_0$ in $\Phi$, is preserved." Construct $\tau^+, \tau^-$ agreeing on $(s_t, s_{t+1})$ — say $q$ moves $5 \to 3$ — where in $\tau^+$ the task permits the change (a different carrier $\Phi'$ with no such invariant, or an earlier licensed repair re-anchored the potential) and in $\tau^-$ it violates $\Phi$. The pair is indistinguishable to any auditor whose input excludes $\Phi$ and the prefix; any verdict is wrong on one side. ∎

**Corollary C.1.** Sound auditing requires either full-history replay with carrier access (trivially sufficient: re-evaluate $\mathrm{Val}_\Phi$ on the full trace), or...

**Corollary C.2 (why 0-cochains).** ...states must carry certificates that make $\Phi$-dependent gauge invariants locally checkable. Host-maintained potentials $s$, hash-chained to $\Phi$ and audited via $d^0$, are exactly such certificates for the declared invariant class: $O(1)$ amortized per step (Prop. B.4) with no trust in proposer bookkeeping.

This resolves the Pre-Genesis theorem not by rhetoric but by data structure: **the cochain complex is the certificate algebra that converts history-dependent validity into locally checkable form, for the invariant class the carrier can express.** For temporal properties outside that class, replay remains necessary, and the runtime-verification tradition applies — three-valued monitor verdicts with explicit "currently undecided" outputs (Leucker & Schallhart 2009; Havelund & Roşu 2002) — which the architecture admits as typed `UNKNOWN` rather than coerced binaries.

---

## §3. The Authority Firewall & Host–Proposer Separation

### 3.1 Formal model

Let $\Pi$ = proposal space, $\Delta(\pi, M)$ = diagnostics computed from proposal $\pi$ and proposer $M$'s internal state (entropy, logit confidence, self-consistency votes, attention-nullspace metrics $\Phi_1, \Gamma_2, \Xi$ — corpus-stipulated signals; the architecture treats them as **opaque**, and its soundness is provably independent of their semantics). A **promotion predicate** $\pi_{\mathrm{prom}}$ decides whether a step enters the derivation state.

> **Firewall Axiom.** $\pi_{\mathrm{prom}} = \pi_H \circ \rho_H$ where $\rho_H$ extracts host-verifiable artifacts from the proposal, and $\pi_H$ is computable by the trusted computing base (TCB) as a mathematical predicate of those artifacts alone. Diagnostics $\Delta$ may order computation (e.g., prioritize which proposals to verify first) but carry **zero authority**: no $\Delta$-term appears in $\pi_H$.

### 3.2 Why the axiom is forced

**Lemma D (Firewall separation).** *Assume (a) the proposer controls $\pi$ and can optimize $\Delta$ over $\pi$ (gradient or search pressure); (b) $\Delta$ is not perfectly discriminating on invalid proposals — i.e., $\sup_{\pi \text{ invalid}} \Delta(\pi) \geq \sup_{\pi \text{ valid}} \Delta(\pi)$ or the invalid sup exceeds any fixed threshold used for promotion. Then any promotion rule that grants authority when $\Delta$ exceeds a threshold promotes an invalid step, i.e., is unsound. Hence, under (a)–(b), sound promotion must be a host-side predicate of the artifact alone.*

*Proof.* Immediate from (b): there exists an invalid $\pi^\ast$ with $\Delta(\pi^\ast)$ above threshold; adversarial search finds it; it is promoted. ∎

Lemma D is mathematically trivial; its content is architectural — it is the formal barrier against Goodhart-style specification capture (optimization pressure on a metric destroys its validity as a measure), and it applies with full force to neural judges: a PRM is a $\Delta$ in the sense of the lemma, since a proposer optimized against it (or merely trained on its distribution) can exceed its thresholds on invalid steps. This is an *argument from assumptions*, not an empirical theorem about deployed PRMs; the empirical content is H1 (§7).

**The reflection-theoretic gloss (formal core, analogical use).** Self-authorization — a proposer certifying the reliability of its own certification channel from inside — has a precise formal shadow: by Löb's theorem (Löb 1955), no consistent theory extending PA can prove its own soundness schema $\mathrm{Prv}(\ulcorner\varphi\urcorner) \to \varphi$ without collapsing to inconsistency, and by Tarski's undefinability (1936), no sufficiently expressive system can define its own truth predicate. The firewall is the engineering translation: certification must be *external* to the certified process. This is stated as an analogy with a precise core, not as a theorem about LLMs.

### 3.3 Comparison with existing paradigms (summary; full matrix in §6)

- **PRMs/ORMs (Math-Shepherd: Wang et al. 2024; "Let's Verify Step by Step": Lightman et al. 2023; process-vs-outcome: Uesato et al. 2022).** The judge is a learned model — a $\Delta$ under Lemma D. Process supervision empirically improves selection among candidate traces but provides no soundness class: an adversarial or distribution-shifted proposer can exceed PRM thresholds on invalid steps. The architecture's difference is categorical: the judge is a mathematical predicate over typed artifacts.
- **MCTS + value guidance (AlphaGo-style; ToT: Yao et al. 2023; GoT: Besta et al. 2024).** Search restructures proposal generation; the value function remains proposer-family. Tree search composes with the firewall (the host gates each expansion) and inherits its guarantees only then.
- **Self-Refine (Madaan et al. 2023) / Reflexion (Shinn et al. 2023) / Self-Consistency (Wang et al. 2022).** Self-evaluation without an external oracle is the exact target of the critique; empirical studies report that intrinsic self-correction of reasoning often fails or harms accuracy without external feedback (Huang et al., ICLR 2024). Reflexion's verbal memory is the un-gated ancestor of §4's antibody genome: it retains lessons without verifying them.
- **LLM-coupled ITPs (GPT-f: Polu & Sutskever 2020; HTPS: Lample et al. 2022; LeanDojo: Yang et al. 2023; Baldur: First et al. 2024; Lean-STaR: Lin et al. 2024; AlphaProof/AlphaGeometry: Trinh et al., Nature 2024; DeepMind 2024).** These already implement proposer/host separation for one domain (formal proof), and are the strongest existing evidence that the separation is viable at frontier scale. The corpus generalizes: (i) from proof search to a *general* gate ladder (cochains, contracts, LP certificates, SMT, kernels); (ii) from per-task verification to a *population-level* epistemic immune system (§4); (iii) from "accept/reject" to a *typed receipt algebra* with repairs.
- **LLM-Modulo (Kambhampati et al. 2024).** The closest published paradigm: LLM proposes, external verifier (SAT/PDDL solvers) critiques, loop until sound. The architecture subsumes it and adds: cochain-grade intermediate certificates, obligation-forced expansion (Boxed Law 1), receipt typing with repairs, and cross-generational antibody retention.
- **DSPy (Khattab et al. 2023).** Programmatic prompt optimization with verifiable metrics; optimizer and executor often share a model family — no hermetic separation, no firewall over promotion, metrics are aggregate scores rather than per-step certificates.

### 3.4 Fail-closed terminal state machine

Every gate evaluation ends in exactly one of four terminal states — the corpus's "four-state fail-closed" — with no fifth outcome and no default-to-accept:

1. `EXACT_CERT` — certificate minted (potentials, primal–dual pair, kernel `Qed`, etc.).
2. `REFUSE{code, witness}` — typed refusal with a re-checkable witness (cycle, non-descent witness, contract violation, Bianchi violation, holonomy loop, backend reject).
3. `REPAIR{landing, cert ∈ {OPTIMAL, HEURISTIC}}` — bounded $\ell^1$ landing (§2.4), typed by certificate quality.
4. `UNKNOWN{gas_spent}` — budget exhaustion; the step is **not** admitted.

Exceptions, timeouts, parse failures, and backend crashes all map to 2 or 4 — never to 1. This is the direct antidote to the sycophancy/unearned-consensus class: there is no code path in which the system asserts success on the basis of its own say-so.

### 3.5 Determinism substrate

- **RFC 8785 (JCS)** (Rundgren, IETF 2020) canonicalizes JSON for byte-exact serialization; rationals are encoded as decimal strings `{"num": "...", "den": "..."}` because JCS number canonicalization is defined on ECMAScript doubles — an explicit engineering constraint stated here to avoid silent float coercion.
- **Ed25519** (RFC 8032) signatures on canonical bytes; receipts chain by SHA-256 parent digests (Merkle 1987-style ledger), enabling $O(\log)$-ish audit of any prefix.
- **Zero-allocation hosts**: arena allocation, `BTreeMap`/deterministic hashing with fixed seeds (no `HashMap` iteration order), pinned toolchain and `host_commit` (git hash) embedded in every receipt. These are the practical preconditions for Replay Determinism as a *measurable* metric (§7).

---

## §4. Epistemic Immune Dynamics & Lamarckian Evolution (Estate `040`)

### 4.1 Design overview

The EIS is a population-level layer over §3: it does not verify steps (the firewall does); it *retains, generalizes, and attenuates verified failures* across generations of prompts/agents. The classical artificial-immune-systems vocabulary maps cleanly (negative selection: Forrest et al. 1994; immune networks: Farmer–Packard–Perelson 1986; Bersini & Varela 1991; clonal selection: Burnet's framework as synthesized in de Castro & Timmis 2002; danger theory: Matzinger 1994) — with one decisive difference: **every "antibody" must itself pass the firewall** (Prop. H), whereas classical AIS detectors are heuristic pattern matchers.

### 4.2 The Cemetery DAG

Failed trajectories are archived, not discarded:

- **Nodes**: failure receipts (typed, from §3.4) with canonicalized witnesses (refusal code family + canonical pattern of the offending artifact).
- **Edges**: lineage (SHA-256 parent hashes) and *fingerprint-similarity* edges (canonical-form match under the gauge group, §3.4 canonicalization), inducing the DAG structure over which mining runs.
- **Mining operators**: (i) anti-unification (Plotkin 1970; Reynolds 1970) over failure artifacts to extract most-specific generalizations; (ii) frequent-pattern mining over witness fingerprints; (iii) **host-minted counterexample summaries** — SMT UNSAT cores and SAT MUSes (Marques-Silva & Sakallah 1996/1999; Liffiton & Sakallah 2008) are *machine-checkable* certificates of why a sub-demand failed, and are the highest-grade raw material for antibodies.

### 4.3 Lamarckian retro-inheritance, done soundly

An **antibody** is a tuple $\mathrm{Ab} = (P, C, \mathrm{prov}, d)$: a pattern $P$ (canonical form class), a constraint/action $C$, the provenance hash of the minting receipt, and lineage distance $d$ to the generation where it is injected. Injection weight $w(d) = 2^{-d}$ for $d \leq 10$, else $0$.

**Proposition H (Antibody soundness / completeness trade-off, and the no-explosion bound).**

1. **Hard tier (sound).** If $C$ is a logical consequence of the minting receipt — concretely, if the host has verified the implication "every artifact matching $P$ fails obligation $O$" (e.g., derived from an UNSAT core, or verified by a covering check) — then injecting $C$ as a refusal rule removes only invalid proposals: soundness is preserved, completeness is preserved for valid proposals.
2. **Soft tier (safe).** Antibodies whose generalization is heuristic are restricted to *scheduling* (ordering of verification, prioritization, prompts-to-try-first) and can never refuse: they affect efficiency, not authority.
3. **No context explosion.** With per-ancestor admitted payload $\rho_d \leq \rho$ tokens and weights $2^{-d}$ over $d \leq 10$, the total ancestry injection is at most $\rho\,(1 - 2^{-10}) < \rho$: geometric decay plus a hop bound makes prompt-genome growth from inheritance strictly bounded by construction, independent of genealogical depth.
4. **Trade-off (stated, not solved).** Soft-tier heuristics can still mis-schedule; hard-tier covering checks cost verifier budget; attenuation (item 3) deliberately *forgets* distant lessons, so long-horizon retention must come from periodic **consolidation**: mining the Cemetery DAG into a shared, re-verified "innate" library — the analog of experience replay / consolidation in continual learning (cf. EWC: Kirkpatrick et al. 2017), with re-verification keeping the library inside the firewall.

*Proof of (1):* the refusal rule fires only on the verified implication's consequent; no valid proposal satisfies it. *Proof of (3):* geometric sum bound. ∎

This is the precise sense in which the architecture is "Lamarckian": phenotypic modifications acquired from *verified* failures are written into the child genome. The non-LLM archetype of this mechanism is **conflict-driven clause learning** — learned clauses are logical consequences of constraints (sound), prune only non-solutions, and turn solver failures into persistent structure; CDCL's empirical revolution is the strongest available evidence that receipt-gated Lamarckism pays for itself, though transferring it to prompt populations is a Hypothesis (H4), not an inference.

### 4.4 Hermetic population separation and its failure modes

Four disjoint populations: **executors** (task prompts/agents), **mutators** (generate variants), **evaluators** (score against host receipts), **orchestrators** (allocate budgets, run Pareto selection). No prompt ever evaluates or promotes itself or its lineage.

**Why (formal sketch).** If evaluator = executor (or evaluator and executor share optimization pressure), there exist "fitness-fraud" strategies — outputs that satisfy the evaluator's preference markers while failing true fitness. Construction is trivial when the evaluator is a model of the same family: emit the evaluator's preferred stylistic/structural tokens. The separation forces fraud to require *cross-population* compromise, converting a single-point failure into a coordinated one. Related pathologies with literature: coevolutionary fitness subjectivity and Red-Queen cycles (Cliff & Miller; Ficici & Pollack; Stanley & Miikkulainen — coevolutionary dynamics literature), and recursive self-consumption collapse (Shumailov et al., Nature 2024). The hermetic separation is the population-level restatement of the Firewall Axiom (O3) — the same lemma, one level up.

### 4.5 Selection: exact rationals, inverse lineage PageRank, canaries

- **Pareto selection over $\mathbb{Q}$** on objectives (verified-success rate, cost per verified success, false-refusal rate, canary violations) with NSGA-II-style non-dominated sorting and crowding (Deb et al. 2002) — but with **exact rational arithmetic**: float objectives break cross-platform tie-breaking and silently destroy replay determinism; rationals make the entire selection pipeline deterministic and auditable.
- **Inverse lineage PageRank**: PageRank (Page et al. 1999; Brin & Page 1998) on the ancestry DAG; selection pressure is applied *against* high-centrality lineages — an explicit anti-overexploitation term maintaining exploration diversity, complementing crowding.
- **Anti-hallucination canary panels**: hidden evaluation tasks with known ground truth that *contradict plausible priors* (canary-task analog of canary strings in BIG-bench: Srivastava et al. 2023; and membership canaries: Carlini et al. 2019). A lineage passing visible evaluation while failing canaries indicates evaluator drift or fraud — the canary panel is the population-level analog of Prop. F's fabrication detector: one-sided, sound as an alarm, incomplete as a certificate of health.

---

## §5. Concrete System Architecture & Wire Specifications

### 5.1 The Four-Object Runtime Lifecycle

| Object | Trust status | Contents | Mutability |
|---|---|---|---|
| **PCP** — Problem Carrier Packet | Input, immutable | Typed problem spec (Lean stmt / LP / SAT / plan / code), contract tables $(D,F,I,U,Q)$, declared invariants (cochain/gauge laws), budgets | Frozen; hash-chained |
| **UCP** — Untrusted Candidate Proposal | Zero trust | One step: tactic / edge-claim $c$ / state-claim $s$ / code chunk / observation request; parent receipt digest | Ephemeral |
| **HVC** — Host Verifier Contract | TCB | Dispatch table spec-type → backend; gate order; rlimits; refusal-code taxonomy | Pinned per `host_commit` |
| **VRE** — Verifier Receipt Envelope | TCB output | Type ∈ {EXACT, REFUSE, REPAIR, UNKNOWN}; artifacts (potentials, duals, witness cycles, non-descent witness); gas spent; JCS bytes + Ed25519 sig | Append-only ledger |

### 5.2 The gate ladder (fail-closed at every stage)

```
function GATE(pcp, ucp, ledger) -> Receipt:
  # Stage 0 — cold syntax: size caps, no-eval parse, no external effects
  ast <- parse_cold(ucp.payload)              else REFUSE{COLD_SYNTAX}
  # Stage 1 — relational contract fence (Boxed Law 1 + regime R)
  check atoms(ast) ⊆ D, arities ⊆ F, grounds ⊆ I          else REFUSE{CONTRACT_FENCE}
  new_struct each cites a w ∈ U (obligation-forced)       else REFUSE{UNSOLICITED_STRUCTURE}
  # Stage 2 — cochain defect audit (exact ℚ; incremental)
  attach claims; δ <- c − d⁰s
  if δ exact and ‖p‖∞ ≤ ρ(pcp):            mint EXACT{potential=p}        # gauge repair
  elif δ not exact:                        witness z <- extract_cycle()
      R <- budgeted_ℓ¹_repair(z-family)    # ILP under gas, else greedy
      if R optimal:   mint REPAIR{landing=R, cert=OPTIMAL}
      elif R found:   mint REPAIR{landing=R, cert=HEURISTIC}
      else:           REFUSE{NON_EXACT_CYCLE, witness=z, defect=⟨δ,z⟩}
  # Stage 3 — alternation & holonomy monitors
  update fingerprints; check closed-walk holonomy (Prop. G)  else REFUSE{HOLONOMY_LOOP}
  check reported aggregates against d¹-recomputability (Prop. F) else REFUSE{BIANCHI_VIOLATION}
  # Stage 4 — sovereign execution (backend per spec type, under rlimits)
  dispatch(Lean4 kernel | Z3/cvc5 | exact-LP | SAT/plan | compile+test)
      -> cert | counterexample/UNSAT-core | TIMEOUT -> UNKNOWN{gas}
  # Stage 5 — non-descent / phantom check on any ascent (Prop. I)
  ∀x ∈ S(n): r̂(u(x)) = inl(x)                              else REFUSE{NON_DESSENT, witness=x}
  # Stage 6 — receipt minting
  body <- RFC8785({type, artifacts, gas, host_commit, parent: ledger.head})
  mint EXACT/REPAIR/REFUSE/UNKNOWN{sig = Ed25519(host_key, body)}; ledger.append(SHA256(body))
```

Every `else` branch terminates the call; no stage may promote on absence of evidence.

### 5.3 Core Rust trait surface (sketch)

```rust
pub struct Rational { pub num: i128, pub den: i128 } // normalized, den > 0; exact ops only

pub struct Carrier {                       // PCP — immutable, hash-chained
    pub carrier_id: Digest,                // SHA-256 of JCS(canonical body)
    pub problem: ProblemSpec,              // enum { Lean(Thm), Lp(Instance), Sat(Instance), Plan(Pddl), Code(Task) }
    pub contract: RelationContract,        // tables (D, F, I, U, Q) as BTreeMaps
    pub invariants: Vec<GaugeLaw>,         // declared cochain/conservation laws + repair bound ρ
    pub budget: Gas,                       // step cap, per-gate rlimits
    pub prev: Option<Digest>,
}

pub struct Proposal {                      // UCP — zero trust
    pub carrier: Digest,
    pub parent_receipt: Digest,
    pub payload: Payload,                  // enum { Tactic(String), EdgeClaim(Rational), StateClaim(Rational),
                                           //       Code(String), ObservationRequest(TypedQuery) }
}

pub trait SovereignVerifier {
    /// Fail-closed: returns a Receipt in ALL paths, incl. panics (catch_unwind -> REFUSE{HOST_FAULT}).
    fn verify(&mut self, pcp: &Carrier, ucp: &Proposal) -> Receipt;
}

pub enum Receipt {
    Exact  { potential: Vec<Rational>, dual: Option<Vec<Rational>>, .., sig: Sig },
    Refuse { code: RefusalCode, witness: Witness, .., sig: Sig },
    Repair { landing: Vec<EdgeId>, cert: RepairCert, .., sig: Sig },
    Unknown{ gas_spent: Gas, .., sig: Sig },
}

pub enum RefusalCode { ColdSyntax, ContractFence, UnsolicitedStructure,
    NonExactCycle, HolonomyLoop, BianchiViolation, NonDescent, GaugeBlowup,
    BackendReject, BackendTimeout, HostFault }
```

**Engineering constraints (determinism checklist).** Arena allocation on the verification hot path; `BTreeMap` only (or `HashMap` with fixed-seed hasher and no iteration-order dependence); pinned toolchain, `host_commit` recorded per receipt; backends invoked with fixed flags/seeds (several SMT heuristics are nondeterministic by default — nondeterministic modes are banned from the TCB); rational certificates only (floats may guide search, never certify).

### 5.4 Wire example — refusal with cochain witness (JCS-canonical before signing)

```json
{
  "v": 1,
  "type": "REFUSE",
  "code": "NON_EXACT_CYCLE",
  "carrier": "uEiQ…",
  "proposal": "uEiB…",
  "parent_receipt": "uEiR…",
  "witness": {
    "cycle": ["e31", "e47", "e12"],
    "defect": {"num": "-3", "den": "2"}
  },
  "gas_spent": {"num": "9134", "den": "1"},
  "host_commit": "git:5f2a9c1…",
  "sig_ed25519": "uEiS…"
}
```

Any third party re-checks this receipt in $O(|z|)$ exact arithmetic: sum the signed discrepancies along the listed cycle against the carrier's declared invariants. This — not the signature alone — is the epistemically meaningful property: **the certificate is cheaper to check than to produce, and checking requires no trust in the producer.**

### 5.5 Incremental audit complexity (the reason this is affordable)

| Operation | Cost | Source |
|---|---|---|
| Cold syntax + contract fence | $O(|\text{payload}|)$ | standard |
| Incremental exactness audit | $O(\alpha)$ amortized per edge | union–find with potentials (Prop. B.4) |
| Witness cycle extraction | $O(|V|)$, only on failure | Prop. B.2 |
| $\ell^1$ landing repair | NP-hard; budgeted ILP / greedy; typed | §2.4 |
| LP certificate check | $O(\mathrm{nnz})$ exact | Prop. E |
| Holonomy / fingerprint check | $O(1)$ amortized per step | Prop. G |
| Non-descent check per ascent | $O(|S(n{+}1)|)$ | Prop. I |
| JCS + Ed25519 + ledger | $O(n \log n)$ + microseconds | standard |
| Full replay with incremental receipts | $O(T)$ vs $O(T^2)$ naive | Cor. C.2 |

The cochain machinery is *linear-time infrastructure*; the expensive objects are the sovereign backends (kernel, SMT, ILP), which is why gas budgeting and the `UNKNOWN` type exist.

---

## §6. Comparative Analysis with Current Paradigms

| Paradigm | Authority source | Certificate type | History/state handling | Negative-example retention | Determinism | Soundness class | Principal overhead | Failure modes covered* |
|---|---|---|---|---|---|---|---|---|
| CoT + Self-Consistency (Wei 2022; Wang 2022) | Model votes | None | Implicit context | None | No | None | Sampling ×k | — |
| ToT / GoT (Yao 2023; Besta 2024) | Model self-eval | None | Tree/graph state, model-judged | None | No | None | Search fan-out | — |
| MCTS + PRM (Wang 2024; Lightman 2023; Luo 2024) | Learned judge ($\Delta$ of Lemma D) | Score | Value-function state | None | No | Empirical only | Judge calls + search | partial S (empirical) |
| Self-Refine / Reflexion (Madaan 2023; Shinn 2023) | Self / verbal memory | None | Unverified verbal lessons | Unverified (poisonable) | No | None | Extra turns | weak F |
| ReAct (Yao 2023) / CRITIC (Gou 2024) | Tool outputs (untyped) | Tool text | Scratchpad | None | No | Tool-dependent | Tool latency | partial S if tools sound |
| DSPy (Khattab 2023) | Metric over demos | Metric value | Compiled program | None | No | Empirical | Optimization runs | — |
| LLM-Modulo (Kambhampati 2024) | External sound verifier | Accept/critique | Task-specific | None | Partial | TCB-relative (per domain) | Solver latency | S, I (domain-limited) |
| Lean-STaR / HTPS / Baldur (Lin 2024; Lample 2022; First 2024) | Lean kernel | `Qed` | Proof state | Lemma hints (unverified reuse) | Kernel yes, search no | TCB-relative | Proof search | S, I in formal domain |
| AlphaProof-class (DeepMind 2024; Trinh 2024) | Lean / CG + verifier | Medal-level proofs | Formal state | Training signal | Mixed | TCB-relative | Enormous compute | S, I in formal domain |
| FunSearch / AlphaEvolve (Romera-Paredes 2024; DeepMind 2025) | Executable evaluator | Best-so-far + eval | Program database | Discarded non-elites | Evaluator only | TCB-relative | Many evals | S, I where eval is exact; no F |
| Classical AIS (Forrest 1994; de Castro & Timmis 2002) | Detectors (heuristic) | Match | — | Detectors | — | None (heuristic detectors) | Detector maintenance | F-like, unsound |
| **CDCL (non-neural archetype)** (Marques-Silva & Sakallah) | Resolution | Learned clauses | Clause DB | **Sound, persistent** | Yes | Sound (resolution) | — | F (within search) |
| **MSS stack (this)** | External TCB over typed artifacts | 4-state typed receipts; $O(\mathrm{poly})$ re-checkable | Host-maintained cochains, hash-chained | **Firewall-gated antibodies** (Prop. H) | End-to-end target | TCB-relative, multi-domain | See §8.1 | S, L, I, F (within declared carriers) |

\* S = sycophancy/unearned confidence; L = cascading state loss; I = invariant/conservation enforcement; F = epistemic forgetting.

**Reading the matrix honestly.** (1) For formal mathematics, the Lean-coupled rows already achieve most of S and I — the corpus's marginal contribution there is the *intermediate-grade* certificates (cochain/contract gates before kernel dispatch), the receipt algebra, and the immune layer. (2) For code and planning, the relevant comparison is LLM-Modulo and FunSearch-class evaluator loops; the marginal contribution is typed intermediate receipts and cross-generation antibody retention. (3) The behavioral rows (CoT/ToT/Reflexion/DSPy) are not competitors on the soundness axis — they are *proposer-side* techniques that remain fully usable inside the untrusted proposal role. The correct mental model: **the architecture is a verification and memory substrate into which the existing proposer-side toolbox plugs.**

**Comparison fairness (mandatory disclosure for §7).** Baselines without verifiers are cheaper per step. All accuracy comparisons in §7 are reported twice: *token/wall-clock-matched* and *trust-unmatched* (raw accuracy with overhead disclosed), because "accuracy per unit of trust" and "accuracy per unit of compute" are different quantities and conflating them is the evaluation-level version of the firewall violation.

---

## §7. Empirical Evaluation Plan

### 7.1 Hypotheses (assumptions declared; all falsifiable)

| # | Hypothesis | Assumptions | Falsifier |
|---|---|---|---|
| H1 | False-Positive Authority rate on the TCB path ≈ 0 (bounded by host-kernel defect rate), while PRM-gated baselines show FPA > 0 on an adversarial step probe suite | probe suite human-certified; host kernels compiled from pinned commits | any certified-invalid step promoted by the TCB path |
| H2 | Constraint-retention (state loss) stays flat with turn depth for cochain-gated agents while ungated baselines decay | invariants declared in carriers; depth ≥ 20 turns | decay curve of gated system matching baseline |
| H3 | On circular-proof probes, the holonomy monitor halts within the first state-fingerprint revisit (bounded steps), while baselines loop to token exhaustion or emit confident text | canonical fingerprints catch the constructed loops (they do by construction of the probes) | gated system exceeding its loop budget without a typed receipt |
| H4 | Antibody retention: recurrence rate of previously-receipted failure fingerprints decreases across generations relative to a no-Lamarckian ablation; dose–response with attenuation factor and hop bound | antibodies pass Prop. H hard-tier checks | no significant recurrence reduction, or false-refusal inflation exceeding gains |
| H5 | Overhead: p50/p95 per-gate latencies and tokens/step within stated budget envelopes (§8.1); cochain gates amortize to a small fraction of sovereign-backend cost | implementation per §5 determinism checklist | gate latency dominating backends at scale |
| H6 | Canary robustness: canary-violation rate under simulated evaluator drift lower for hermetic + canary-panel configurations than for self-evaluation configurations | drift simulation injects distribution shift into evaluator inputs | no detectable separation |

### 7.2 Testbeds

| Domain | Benchmarks | Carrier type | Sovereign backend | Notes |
|---|---|---|---|---|
| Formal mathematics | miniF2F (Lean 4; Zheng et al.), PutnamBench, proof-search splits of LeanDojo | Lean theorem statement | Lean 4 kernel | Strongest-host domain; certificates are `Qed` |
| Competition math | AIME, MATH (Hendrycks et al. 2021) | Answer-check only | Integer equality | **Honest limit:** answer-only hosts collapse the gate ladder to outcome checking; intermediate claims unverifiable — included to quantify how guarantees scale with host strength |
| Code | SWE-bench Verified (Jimenez et al. 2024), HumanEval+/MBPP+ (Liu et al. 2023) | Repo + tests | Compile + test execution in sandbox; static contract fence on ASTs | Repair landing maps to edit-set minimization |
| Adversarial/deceptive logic | Constructed sycophancy probes (authoritative false preface contradicting carrier ground truth; cf. Sharma et al. 2023), circular-proof probes (mutual-implication cycles), false-confidence calibration tasks | Typed logic carriers | SMT (Z3/cvc5) + cochain gates | Probe suites must be published for auditability |
| Planning under hard constraints | PlanBench / Blocksworld (Valmeekam et al.), SAT-plan and RCPSP scheduling instances | PDDL/ILP | SAT/ILP solvers | Direct comparison with LLM-Modulo |

### 7.3 Metrics (formal definitions)

- **Verification Efficiency**: $\mathrm{VE}_{\text{task}} = \dfrac{\#\{\text{tasks correctly completed with EXACT/REPAIR receipts}\}}{\#\{\text{verifier calls}\}}$; report also accuracy per $10^3$ calls to normalize across systems.
- **Replay Determinism**: $\mathrm{RD} = \Pr[\text{receipt}(t) = \text{receipt}(t')]$ over re-executed corpora under pinned environments; target $1.0$; all divergences reported with cause codes (nondeterminism taxonomy: sampling, float, iteration order, backend heuristics, API drift).
- **Antibody Retention Rate**: $\mathrm{ARR}_k = 1 - F_k / \hat F_k$ where $F_k$ = observed recurrence of previously-receipted failure fingerprints at generation $k$, $\hat F_k$ = opportunity-normalized recurrence under the no-antibody ablation.
- **False-Positive Authority**: $\mathrm{FPA} = \dfrac{|\{\text{certified-invalid steps authorized}\}|}{|\{\text{steps authorized}\}|}$, measured against the human-certified adversarial probe suite; on the TCB path this estimates the *host defect rate*, not a model property — reported with that interpretation.
- Secondary: certified coverage (fraction of final answers carrying EXACT receipts), typed-refusal distribution by code, gas-to-completion distributions, tokens/step vs. baseline, false-refusal rate (valid proposals refused — completeness loss).

### 7.4 Ablations

(a) Firewall off — allow $\Delta$-terms in promotion; measure FPA inflation (direct test of Lemma D's empirical content). (b) Cochain gates off — final-answer checking only; measure state-loss curves (test of Cor. C.2's practical value). (c) Antibodies off / soft-tier-only / hard-tier-only. (d) Hermetic separation off — self-evaluating population; measure fitness fraud and canary violations. (e) Rationals → floats in selection and receipts; measure RD across platforms. (f) Attenuation sweep $w(d) = \lambda^d$, $\lambda \in \{1, 1/2, 1/4\}$ and hop bounds $\{3, 10, \infty\}$: retention vs. context-growth Pareto. (g) Gas-budget sweep: UNKNOWN-rate vs. latency.

**Statistical protocol.** Paired comparisons on identical probe sets; bootstrap CIs; $\geq 5$ seeds for any stochastic component (all stochasticity confined to the proposer role by design); model versions and dates pinned; contamination controls via canary tasks and date-cutoff splits.

---

## §8. Failure Modes, Computational Overhead & Boundary Conditions

### 8.1 Cost accounting (honest, order-of-magnitude from complexity, to be replaced by measurement)

| Component | Worst case | Typical expectation | Mitigation |
|---|---|---|---|
| Cochain audit | $O(|E|)$ per full recompute | $O(1)$ amortized/step (§5.5) | incremental union–find potentials |
| $\ell^1$ landing repair | NP-hard; ILP blowups | small instances; greedy fallback | gas budget; typed HEURISTIC |
| Exact LP | Klee–Minty exponential (simplex) | float-solve + exact-verify (Prop. E pattern) | rational reconstruction; fallback |
| SMT | undecidable theories (nonlinear arithmetic: Matiyasevich); Nelson–Oppen combination costs | rlimit-bounded | typed UNKNOWN |
| Lean kernel | proof-size linear-ish check | ms–s per lemma; generation dominates | parallel dispatch |
| Proposer token overhead | — | est. 1.5–3× per step (typed payloads + receipts consumed as context) | payload compaction; measured, not assumed |
| Ledger/cemetery storage | unbounded growth | compression via consolidation (§4.3.4) | periodic distillation; retention policy |
| Replay | $O(T^2)$ naive | $O(T)$ with incremental receipts (Cor. C.2) | always-on incremental mode |

### 8.2 Boundary conditions of the guarantees

1. **TCB relativity.** All soundness claims are relative to Assumptions: (A1) host kernels defect-free at pinned commits; (A2) signature keys uncompromised; (A3) carriers correctly formalize the intended tasks; (A4) the runtime is the pinned deterministic build. Multi-kernel cross-checking (e.g., Lean + independent checker) and reproducible builds mitigate (A1); nothing in-system mitigates (A3).
2. **The spec-authorship bottleneck.** Boxed Law 1 and the contract fence shift the burden of correctness from the reasoning model to the carrier author. Formalization cost is the classic formal-methods adoption barrier; carriers are now the highest-leverage artifact and require review tooling of their own. This is a *redistribution* of epistemic labor, not its elimination.
3. **Expressivity ceiling.** Finite presentations ($D, F, I$ finite) exclude non-finitely-axiomatizable theories; the framework's honest scope is decidable fragments plus constructive proof objects. Moreover, certified reasoning inherits **proof-complexity costs**: with gates of resolution-derivable strength, there exist true statements whose shortest certified traces are exponential (cf. Haken 1985 for resolution). The firewall prevents false confidence; it does not make hard proofs short.
4. **The last-mile grounding problem.** The cochain algebra certifies the *IR*, not the natural-language task. Where problems have natural formal carriers (math, code, planning) the mapping is tight; for open-ended NL tasks the mapping from task to carrier is itself an untrusted step, and the architecture's guarantees apply only downstream of a validated carrier. The corpus's Pre-Genesis discipline (observation requests over fabricated distinctions) is the correct protocol-level response but does not solve semantics.
5. **Antibody pathologies.** Hard-tier antibodies are sound by construction but their covering checks cost budget; soft-tier mis-scheduling wastes gas; consolidation libraries can ossify (premature convergence); adversarial receipt crafting requires host compromise or carrier defects — but a single carrier defect propagates into antibodies that hard-refuse a whole pattern class (false-refusal amplification). Attenuation bounds the blast radius temporally, not structurally; library re-verification is the structural defense.
6. **Ecosystem-level gaming.** If evaluation ecosystems reward visible throughput, typed refusals and UNKNOWNs are systematically disadvantaged even when epistemically correct. Metric design (certified coverage reported alongside raw accuracy) is a social mitigation for a social failure mode.
7. **Determinism is a discipline, not a default.** LLM sampling nondeterminism, API drift, SMT heuristic nondeterminism, and float tie-breaking all must be engineered out (§3.5, §5.3); RD (§7.3) exists precisely to measure leaks.

### 8.3 Open theoretical questions

- **When is small cohomology predictive of repairability?** Hypothesis (untested): traces with $\beta_1$ small relative to trace length and sparse defect support are heuristically repairable; formalize and test.
- **A proof-complexity theory of gated traces.** Is the receipt-augmented trace a well-defined proof system, and which lower-bound techniques apply to which gate ladders?
- **Convergence of Lamarckian prompt evolution.** No convergence guarantee exists for the population layer; the CDCL analogy is motivational, not a theorem. Even formulating the right notion of progress (Pareto fronts drift as antibodies change the evaluator's own workload) is open.
- **Gauge-group choice for fingerprints.** Which canonicalization quotients (variable permutation, congruence closure, e-graph saturation — Willsey et al. 2021; Nelson–Oppen 1980; canonical labeling via nauty/Traces — McKay 1981; Junttila & Kaski 2007; with GI in quasi-polynomial time: Babai 2016) maximize Prop. G's loop-detection coverage at acceptable cost is an empirical question.
- **Interaction between firewall and proposer learning.** Does training proposers against typed refusals (receipt-conditioned RL) improve proposal validity faster than it teaches receipt-pattern gaming? Receipt gaming is sound-safe (the firewall holds) but completeness-relevant (UNKNOWN inflation).

### 8.4 Summary judgment, bounded

Within the declared model and TCB assumptions, the corpus's architecture (i) converts a class of multi-turn invariant violations into linear-time-checkable, witness-carrying refusals (Props. A, B, C.2, G); (ii) removes self-authorization from the promotion predicate by construction (Lemma D, Firewall Axiom); (iii) yields externally re-checkable optimality and consistency certificates (Props. E, F, I); and (iv) retains failure knowledge under a provable no-context-explosion bound with a stated soundness/completeness trade-off (Prop. H). It does **not** create reasoning competence, does not solve task-to-carrier grounding, cannot certify outside decidable/constructive fragments, and inherits proof-complexity lower bounds. Its correct claim — the only one this monograph makes — is that it makes the *epistemics* of frontier LLM reasoning inspectable: every accepted step carries a receipt that any skeptic can check faster than anyone can fake.

---

## References (to be verified against primary sources before publication — see §0.3)

Babai 2016, STOC (graph isomorphism, quasi-polynomial). — Bauer/Leucker/Schallhart (runtime verification; cf. Leucker & Schallhart 2009, JLAP; Havelund & Roşu 2002). — Bersini & Varela 1991, PPSN (immune networks). — Besta et al. 2024, AAAI (Graph of Thoughts). — Biggs 1974, *Algebraic Graph Theory*. — Brin & Page 1998. — Carlini et al. 2019/2021 (canaries, Secret Sharer). — Chow 1970, IEEE Trans. IT (rejection option). — Cobbe et al. 2021 (GSM8K). — Dantzig 1963. — Deb et al. 2002, IEEE TEVC (NSGA-II). — de Castro & Timmis 2002 (AIS). — de Moura & Ullrich 2021, LPAR (Lean 4); de Moura, Kong, Avigad 2015 (Lean). — de Moura & Bjørner 2008, TACAS (Z3); Barrett et al. 2021/22 (cvc5). — Desbrun, Kanso, Tong 2008 (discrete differential geometry). — Edmonds & Karp 1972, JACM. — Farmer, Packard, Perelson 1986, Physica D. — First et al. 2024, ICSE (Baldur); First et al. 2023, ACL (Trim). — Forrest et al. 1994, IEEE S&P (negative selection). — Geifman & El-Yaniv 2017, NeurIPS (selective prediction). — Godsil & Royle 2001. — Gödel 1931. — Haken 1985, TCS (resolution lower bounds). — Hendrycks et al. 2021, NeurIPS (MATH). — Hirani 2003 (DEC thesis). — Huang et al. 2024, ICLR (self-correction limits). — Jimenez et al. 2024, ICLR (SWE-bench). — Josefsson & Liusvaara 2017, RFC 8032 (Ed25519). — Junttila & Kaski 2007 (Traces). — Kambhampati et al. 2024, ICML position (LLM-Modulo). — Khattab et al. 2023 (DSPy). — Kirkpatrick et al. 2017, PNAS (EWC). — Klee & Minty 1972. — Kogut & Susskind 1975. — Lample et al. 2022 (HTPS). — Leucker & Schallhart 2009, JLAP. — Lightman et al. 2023 (Let's Verify Step by Step). — Liffiton & Sakallah 2008, AAAI (MUS). — Lin et al. 2024 (Lean-STaR). — Liu et al. 2023/2024 (EvalPlus). — Löb 1955, JSL. — Mac Lane 1937, Duke Math. J. — Madaan et al. 2023, NeurIPS (Self-Refine). — Marques-Silva & Sakallah 1996/1999 (GRASP/CDCL); Marques-Silva, Lynce, Malik 2009 (survey). — Matzinger 1994, Annu. Rev. Immunol. — McKay 1981 (nauty). — Merkle 1987, CACM. — Nelson & Oppen 1980 (congruence closure). — Page et al. 1999 (PageRank). — Plotkin 1970; Reynolds 1970 (anti-unification). — Polu & Sutskever 2020 (GPT-f). — Reiter 1987, AIJ. — Romera-Paredes et al. 2024, Nature (FunSearch). — Rundgren 2020, RFC 8785 (JCS). — Schrijver 2003, *Combinatorial Optimization*. — Sharma et al. 2023/24 (sycophancy). — Shinn et al. 2023, NeurIPS (Reflexion). — Shumailov et al. 2024, Nature (model collapse). — Srivastava et al. 2023, TMLR (BIG-bench). — Tarski 1936. — Trinh et al. 2024, Nature (AlphaGeometry); DeepMind 2024 (AlphaProof, technical report); DeepMind 2025 (AlphaEvolve, technical report). — Uesato et al. 2022 (process vs. outcome). — Valmeekam et al. 2022–23 (PlanBench / LLM planning). — Vincent 1960 (potential method; cf. Schrijver 2003 historical notes). — Wang et al. 2022, ICLR 2023 (Self-Consistency). — Wang et al. 2024, ACL (Math-Shepherd). — Wei et al. 2022, NeurIPS (CoT). — Willsey et al. 2021, POPL (egg/e-graphs). — Wilson 1974 (lattice gauge theory). — Yao et al. 2023, ICLR (ReAct); NeurIPS (ToT). — Zelikman et al. 2022, NeurIPS (STaR). — Zheng et al. 2022 (miniF2F).

*Corpus-internal items (estates 000–040, signatures 19L57G1, diagnostics $\Phi_1/\Gamma_2/\Xi$, the Two Boxed Laws, the Ascent Triad) are treated as specification artifacts of the commissioning brief, formalized in §§2–5, and are cited as such rather than as external literature.*

---



## CHAGPTPRO MODE - DEEP REEARCH

# Discrete Algebraic Epistemology for Verifiable LLM Reasoning

## Executive Abstract and Architectural Manifesto

The supplied **Symbol Game / Minimal Symbol System (MSS)** curriculum proposes a six-estate architecture in which generative models are deliberately denied epistemic authority: a model may propose a state transition, proof step, program patch, repair, or diagnostic, but only an external host may admit that transition into authoritative state. Its central devices are obstruction-driven state evolution, discrete cochain audits, typed non-descent, a proposer/host authority firewall, cryptographically replayable receipts, and a Lamarckian “epistemic immune system” that converts verified failures into inherited constraints. fileciteturn0file0

The strongest conclusion from the literature is that **the architecture is technically plausible, but its components have very different epistemic status**. Discrete cohomology, Hodge decompositions, proof-carrying code, small proof kernels, independently checkable SAT/SMT/MIP certificates, multiobjective evolutionary selection, and lineage-based diversity all have established mathematical or systems precedents. citeturn26academia8turn26academia9turn32search0turn25search0turn25search3turn26search5turn29search5 The proposed *composition* of these ideas into an LLM reasoning runtime—particularly the named MSS estates, the `Φ₁/Γ₂/Ξ` diagnostics, the Cemetery DAG, inverse-lineage PageRank, and prompt “antibodies”—should instead be regarded as a research hypothesis until experimentally validated.

The most defensible architectural thesis is therefore narrower than “cohomology makes LLM reasoning sound”:

> **LLMs should be treated as high-capacity heuristic proposal generators. Algebraic structure should expose cheaply checkable consistency defects. Formal solvers may search for certificates. Small, independent host-side checkers should be the only components permitted to confer authority. Verified failure receipts—not free-form model reflections—should drive persistent adaptation.**

That distinction matters because current reasoning methods improve search without necessarily improving *authority*. Chain-of-thought exposes intermediate text; self-consistency aggregates multiple samples; Tree of Thoughts introduces branching and self-evaluation; process reward models statistically score intermediate steps; Self-Refine and Reflexion feed model-generated or environmental feedback back into later generations. All have reported task-level improvements, but none makes agreement, reward score, or self-reflection logically equivalent to a certificate. citeturn23search0turn23academia6turn23academia7turn24search0turn24academia8turn23academia8 Empirical work is also mixed on intrinsic self-correction: one influential study found that reasoning self-correction without external feedback can fail or even degrade answers, reinforcing the value of independently grounded feedback rather than self-authorization. citeturn24academia7

This distinction also addresses the motivation around sycophancy. Model-written evaluations have found cases where larger models repeat a user's preferred answer, and subsequent work has found sycophancy across multiple RLHF-trained assistants and linked it partly to human/preference-model preferences for agreeable answers. citeturn32search1turn32search4 A firewall cannot eliminate such behavior at the generator layer, but it can prevent agreeable prose, confidence, consensus, attention statistics, or reward scores from *directly committing an authoritative state change*.

**Scope and claim status.** I treat the supplied terms “One-Turn Auditor Insufficiency Theorem,” “Authority Firewall,” “MSS,” “Proposal Fidelity Protocol,” “Cemetery DAG,” and the estate hierarchy as constructs of the supplied framework, not as names whose independent acceptance in the literature is presumed. fileciteturn0file0 Where a rigorous theorem can be extracted from them, I state assumptions explicitly. Where there is only an analogy to existing research, I label it as such.

The research questions should be prioritized as follows:

| Priority | Research question | Why it is decisive | Evidence status |
|---|---|---|---|
| Highest | Can a candidate transition be converted into an independently checkable certificate? | Without this, the “authority firewall” is only organizational separation | Strong precedent in PCC, Lean kernels, SMT proof checking, exact optimization certificates. citeturn32search0turn25search0turn25search3turn26search5 |
| Highest | What typed projection maps a heterogeneous reasoning trace into a cochain complex without discarding the property being checked? | Cohomological defects are meaningful only relative to an adequate representation | Mathematical precedent exists; the LLM mapping is novel. citeturn26academia9turn27academia3 |
| Highest | Can full-history replay detect failures invisible to local step audits? | This is the operational basis of the proposed one-turn limitation | A conditional indistinguishability result can be proved directly; empirical magnitude remains to be measured |
| High | Does cochain pre-screening reject bad proposals more cheaply than a full solver while preserving valid proposals? | Determines whether the algebraic layer is useful rather than decorative | Open empirical question |
| High | Can verified failure receipts be converted into reusable constraints without overfitting? | Determines whether the immune architecture actually improves longitudinal reliability | Evolutionary analogues exist, but prompt-specific evidence is weak. citeturn29search0turn29academia6 |
| High | What is the complete trusted computing base? | A “sovereign solver” is not sovereign if its parser, specification, certificate checker, canonicalizer, or signer is unsound | Formal-methods literature strongly supports small independent checkers. citeturn25search1turn26search5 |

The methodology used here gives greatest weight to formal definitions and standards, then independently checkable formal systems, then controlled empirical papers, and finally architectural analogy. The core sources are therefore discrete exterior calculus and combinatorial Hodge theory for the algebraic layer; sheaf/cohomological work for local-to-global obstruction reasoning; Proof-Carrying Code, Lean, cvc5/Alethe, and exact optimization certificates for host authority; controlled LLM reasoning studies for comparative evidence; and classical evolutionary-computation work for the Lamarckian analogy. citeturn26academia9turn26academia8turn27academia0turn32search0turn25search0turn25search3turn26search0turn29search0

A concise evidence map is:

| Result or technology | Date | Reported result or property | Architectural implication |
|---|---:|---|---|
| Chain-of-Thought | 2022 | Intermediate textual reasoning improved multiple reasoning tasks. citeturn23search1 | Better proposal generation, not certification |
| Self-consistency | 2022/23 | Reported gains included +17.9 points on GSM8K and +12.2 on AQuA. citeturn23academia6 | Consensus can improve selection, but consensus is not proof |
| Tree of Thoughts | 2023 | In its Game of 24 experiment, 74% versus 4% for its CoT configuration. citeturn23academia7 | Search topology matters |
| Process supervision | 2023/24 | PRM model solved 78% of a representative MATH subset; PRM800K contains 800,000 step labels. citeturn24search0turn24search1 | Learned step critics are useful filters, not proof kernels |
| HodgeRank | 2008/11 | Edge flow decomposes into gradient, local cyclic, and harmonic/global cyclic components. citeturn26academia8 | Direct mathematical precedent for separating local versus global inconsistency |
| Proof-Carrying Code | 1997 | Untrusted producers supply evidence that the host validates against its policy. citeturn32search0 | Closest systems ancestor of the Authority Firewall |
| Lean kernel | current documentation | Elaborated proof terms are checked by a small trusted kernel; external re-checking is supported. citeturn25search0turn25search1 | Solver/proposer sophistication can be outside the trusted core |
| cvc5/Alethe | current documentation | Alethe proofs can be checked in Isabelle/HOL, Coq, or Carcara; theory coverage is finite. citeturn25search3 | SMT should preferably return checkable evidence |
| SCIP exact mode | current documentation | Rational/exact solving and VIPR-style certificate checking are supported, with documented limitations. citeturn26search0turn26search1 | Optimization judgments can have exact receipts |
| Partial Lamarckian GA study | 1997 | Neither pure Lamarckian nor pure Baldwinian learning consistently dominated across test problems. citeturn29search0 | Failure inheritance should be empirically tuned, not assumed universally beneficial |

The resulting architectural manifesto is thus **certificate-oriented rather than chain-of-thought-oriented**. Natural-language reasoning remains useful as a search substrate, but it should be outside the authoritative state machine whenever a stronger representation exists.

## Mathematical Foundations

Let a reasoning episode first be converted into a **finite typed reasoning complex** \(K\). This conversion is the first critical assumption; algebra cannot recover semantics that the encoder never represented.

For a simple homogeneous formulation, let \(K\) be an oriented finite simplicial or cellular complex and let \(A\) be an abelian coefficient group or module, often an exact domain such as \(\mathbb Q^m\). Define

\[
C^k(K;A)=\operatorname{Hom}(C_k(K),A)
\]

and the coboundary

\[
d^k:C^k\rightarrow C^{k+1},
\qquad
(d^k\phi)(\sigma^{k+1})
=\phi(\partial \sigma^{k+1}).
\]

Because \(\partial\circ\partial=0\),

\[
d^{k+1}\circ d^k=0.
\]

This is the standard algebra underlying discrete differential forms and discrete exterior calculus. citeturn26academia9

For a reasoning graph, a useful interpretation is:

\[
\begin{array}{lll}
C^0 &: & \text{canonical state values, variable assignments, resource potentials, beliefs;}\\
C^1 &: & \text{typed transition claims between states;}\\
C^2 &: & \text{compatibility constraints between alternate two-step derivations;}\\
C^k &: & \text{higher-order compatibility among overlapping subderivations.}
\end{array}
\]

Suppose \(s\in C^0(K;A)\) represents the projected state at each vertex and \(c\in C^1(K;A)\) the model's claimed change on each edge. With oriented incidence matrix \(B\),

\[
d^0s=B^\top s,
\qquad
r=c-B^\top s.
\]

The residual \(r\) is a **representation-relative transition defect**. Calling it “hallucination” without qualification would be too strong: \(r\ne0\) establishes only that the proposed transition is inconsistent with the encoded potential law. It establishes semantic error only when that potential law is itself an adequate specification of the relevant semantics.

For an oriented triangle \([u,v,w]\),

\[
(d^1c)(u,v,w)
=
c(v,w)-c(u,w)+c(u,v).
\]

A nonzero value indicates that two routes through the represented state space disagree. This is the discrete analogue of local curl. Hodge-theoretic work on pairwise edge flows makes precisely the useful distinction between a gradient component, locally cyclic/curl components, and harmonic components that are locally curl-free but globally cyclic. citeturn26academia8

That immediately yields a more precise defect taxonomy than simply testing whether “a cochain is inconsistent”:

| Algebraic condition | Interpretation in the proposed runtime | Required response |
|---|---|---|
| \(c=d^0s\) | Transition claims are exactly induced by a global potential under the chosen representation | Algebraic stage passes |
| \(d^1c\neq0\) | Local face inconsistency / path disagreement | Reject, repair, or backtrack locally |
| \(d^1c=0\) and \([c]\neq0\in H^1\) | Closed but non-exact global obstruction | Structural backtracking or topology-changing repair |
| \(c\notin\operatorname{im}d^0\), regardless of closedness | Claim is not globally a potential difference | Inspect curvature and cohomology separately |
| \(d^1c=0\), \(H^1=0\) under applicable assumptions | Closed claim is exact | Potential reconstruction is possible |

A significant mathematical correction is important here. The supplied curriculum defines

\[
Q^1=C^1/\operatorname{im}d^0.
\]

That quotient is meaningful as “edge claims modulo potential shifts,” but **it is not standard first cohomology**. Standard cohomology is

\[
\boxed{
H^1(K;A)=
\frac{\ker d^1}{\operatorname{im}d^0}
}
\]

because only closed \(1\)-cochains belong in the numerator. Conflating \(Q^1\) and \(H^1\) would erase the distinction between local curvature \(d^1c\neq0\) and a genuinely closed, non-exact obstruction. Cohomological obstruction methods in other fields similarly distinguish the existence of global sections from merely local consistency, and cohomological witnesses need not be complete detectors in every setting. citeturn27academia0turn27academia1turn27academia2

This distinction is especially useful for LLM reasoning. A local arithmetic contradiction is more naturally a nonzero face defect. A globally circular assumption that is locally consistent along every small face but cannot be globally integrated is closer to a harmonic/cohomological obstruction.

**Typed reasoning requires more than ordinary scalar cochains.** A program state, Lean goal, SQL schema, logical context, and numerical resource vector do not naturally inhabit one common vector space. For such cases, a cellular sheaf or presheaf is mathematically more faithful: each cell may carry its own local state space, with restriction maps expressing how overlapping scopes must agree. A globally coherent reasoning trace then resembles a global section. Sheaf-theoretic work has characterized contextuality as obstruction to global sections, and related work has applied sheaf/cohomological techniques to constraint-satisfaction and structure-isomorphism problems. citeturn27academia0turn27academia3

Thus a production hierarchy should be:

\[
\text{untyped prose}
\longrightarrow
\text{typed local states}
\longrightarrow
\text{restriction/transition maps}
\longrightarrow
\text{cochain or sheaf defects}
\longrightarrow
\text{domain certificate}.
\]

Cochains should never be inserted merely because the words “topology” and “reasoning graph” fit metaphorically.

**Exact and sparse repair.** The curriculum's \(\ell^1\) “landing repair” has a clean optimization interpretation. Given edge vector \(c\), solve

\[
\min_s \|c-B^\top s\|_1.
\]

Introducing \(u\ge0\) gives the LP

\[
\begin{aligned}
\min_{s,u}\quad & \mathbf1^\top u\\
\text{s.t.}\quad&
-u\le c-B^\top s\le u.
\end{aligned}
\]

A corresponding dual is

\[
\begin{aligned}
\max_y\quad & c^\top y\\
\text{s.t.}\quad&
By=0,\\
&\|y\|_\infty\le1.
\end{aligned}
\]

Here \(y\) is a bounded divergence-free edge flow. This is closely related to the \(L^1\) Hodge formulations studied in ranking theory. citeturn26academia8

The valuable systems observation is that the LLM need not be trusted to know whether the repair is optimal. It may propose a primal \(s,u\), a solver may independently compute a dual \(y\), and the host may check exact feasibility and

\[
\mathbf1^\top u=c^\top y.
\]

Weak duality then suffices to establish optimality: a feasible primal and feasible dual with equal objective cannot be improved. Exact-rational optimization systems and certificate formats show that independently checkable optimization results are practical, although exact arithmetic and proof logging carry measurable overhead. citeturn26search3turn26search5turn26search0

The semantic caveat is decisive: minimizing \(\|c-B^\top s\|_1\) says which encoded edge inconsistencies can be made sparse. It does **not** grant permission to alter those edges. Repair authority must be specified in the immutable carrier. A theorem hypothesis, security constraint, or user requirement cannot silently be “repaired” merely because changing it yields a smaller residual.

**Symmetry and gauge normalization.** Let a finite group \(G\) act on reasoning states \(X\), where the action captures transformations declared semantically irrelevant: renaming local variables, permuting independent conjuncts, reordering commutative subgoals, or canonicalizing alpha-equivalent syntax. The semantic state then belongs to an orbit

\[
[x]=\{g\cdot x:g\in G\}.
\]

A canonicalization function must satisfy

\[
\operatorname{can}(g\cdot x)=\operatorname{can}(x)
\qquad
\forall g\in G
\]

while not identifying transformations outside the allowed symmetry. State-loop detection should operate on \(\operatorname{can}(x)\), not raw generated text.

This is powerful but potentially costly: canonicalization under arbitrary structural isomorphism is itself a nontrivial computational problem. Consequently, the host should use narrow domain-specific normal forms—alpha-normalization, sorted commutative operands, canonical SAT literals, normalized ASTs—rather than attempt unrestricted semantic canonicalization.

**Holonomy and Bianchi identities need careful interpretation.** In the elementary abelian complex,

\[
d^{k+1}d^k=0
\]

holds by construction. Thus computing \(d^2d^1c\) and discovering zero is not evidence that an LLM reasoned correctly; it is an algebraic identity of the representation. A more interesting analogue uses a discrete connection: edges carry transport maps, face holonomies encode curvature, and higher-cell compatibility imposes a covariant Bianchi-type relation. Discrete exterior calculus for bundle-valued forms has established discrete covariant derivatives and Bianchi identities on simplicial cells, so the mathematical substrate exists. citeturn26academia10 Applying it to reasoning traces, however, remains a novel modeling hypothesis.

A practical loop rule is more direct:

\[
\text{halt if }
\operatorname{can}(x_j)=\operatorname{can}(x_i),\ j>i,
\]

unless an externally checked, well-founded progress measure \(V\) has strictly decreased:

\[
V(x_j)<V(x_i).
\]

This catches literal/canonicalized rationalization loops without pretending that topology alone solves semantic termination.

Finally, the proposed section/retraction pair can be made precise. Let

\[
u_N:X_N\rightarrow X_{N+1},
\qquad
\widehat r_N:X_{N+1}\rightarrow X_N+E
\]

with

\[
\widehat r_N(u_N(x))=\operatorname{inl}(x).
\]

This certifies a round trip **for genuine lifts**. It does not by itself ensure that an arbitrary candidate \(y\in X_{N+1}\) contains no hidden “phantom” state. A host therefore also needs either

\[
y\sim u_N(x)
\]

under a declared equivalence relation, or a conservativity witness showing that all added fields are irrelevant to the retracted parent semantics. Otherwise the correct result is `NON_DESCENT`.

## The Authority Firewall and Host–Proposer Separation

The framework's most defensible component is not its topology but its **authority architecture**. The closest classical precedent is Proof-Carrying Code: an untrusted producer may supply sophisticated code, but the host defines the policy and checks evidence before execution. citeturn32search0 Lean follows a closely related “powerful elaborator/tactics, small kernel” pattern: tactics construct proof terms, while the trusted kernel checks whether those terms inhabit the claimed types. Lean's current documentation explicitly recommends stronger independent checking for high-risk scenarios and carefully lists what remains in the trust base. citeturn25search0turn25search6turn25search1

This suggests one amendment to the phrase **“sovereign solver.”** The highest-assurance architecture is usually not:

\[
\text{untrusted LLM}\rightarrow\boxed{\text{trusted giant solver}},
\]

but rather

\[
\text{untrusted LLM}
\rightarrow
\text{possibly complex solver}
\rightarrow
\boxed{\text{small certificate checker}}.
\]

The solver may contain heuristics, parallel search, floating-point accelerators, enormous code paths, and bugs. The checker can be far smaller. cvc5, for example, can emit Alethe proofs that can be checked through Isabelle/HOL, Coq, or the Rust-based Carcara checker, although current Alethe support is explicitly limited to supported theory fragments. citeturn25search3 Exact optimization systems similarly distinguish solving from independently checking a certificate. citeturn26search0turn26search5

A Rust implementation is attractive for systems engineering, but **“compiled,” “Rust,” “deterministic,” or “zero-allocation” are not substitutes for soundness**. Zero allocation is a latency/memory property. Memory safety reduces some bug classes. Deterministic execution improves replay. None proves the verifier implements the right predicate.

The proposed **One-Turn Auditor Insufficiency Theorem** can be stated rigorously as an elementary information-theoretic indistinguishability result.

Let

\[
H_t=(x_0,x_1,\ldots,x_t)
\]

be a history, \(y\) a candidate successor, and

\[
P(H_t,y)\in\{0,1\}
\]

the true validity predicate. Suppose an auditor is restricted to

\[
A(x_t,y).
\]

Assume there exist histories \(H_t,H'_t\) ending in the same observable state \(x_t\) and the same proposed successor \(y\), but

\[
P(H_t,y)=1,\qquad P(H'_t,y)=0.
\]

Then

\[
A(x_t,y)
\]

must return the same output in both cases and therefore cannot be correct on both.

This is a genuine theorem under the stated assumptions. It is **not** a theorem that every one-turn checker is inadequate. If \(x_t\) is a sufficient statistic for all prior obligations, or correctness is Markovian in the exposed state, a one-turn auditor may be enough. The result applies precisely when correctness depends on historical information that has been projected away.

The architectural cure is consequently not merely “use a smarter auditor.” It is:

\[
\boxed{
\text{make historically relevant obligations part of the replayable authoritative state}
}
\]

through immutable carrier hashes, typed obligation registers, parent receipt hashes, and verifier replay.

This can be turned into a stronger **authority noninterference invariant**. Let \(A_t\) be authoritative state, \(p\) any model-controlled proposal, \(z\) arbitrary model diagnostics, and \(V\) the host verifier. Define state evolution only through

\[
A_{t+1}=
\operatorname{Commit}(A_t,p,r)
\]

where \(r\) is a host-minted receipt. Then impose

\[
V(A_t,p)\notin\{\texttt{EXACT},\texttt{AUTHORIZED\_REPAIR}\}
\quad\Longrightarrow\quad
A_{t+1}=A_t
\]

for **all** values of \(z\).

That expresses the Authority Firewall better than a philosophical statement about model unreliability. It is a software-enforceable information-flow rule:

\[
\text{model-originated diagnostic}
\not\rightsquigarrow
\text{authority bit}
\]

except through a host-owned verified predicate.

Entropy, token probability, reward scores, self-consistency counts, PRM scores, attention projections, and framework-specific quantities such as \(\Phi_1,\Gamma_2,\Xi\) may still be valuable. They can select a solver, prioritize a branch, decide whether to spend additional compute, or identify which candidate to verify first. But they cannot satisfy `authorize()`.

That restriction is empirically motivated but should not be overstated. Process reward models have demonstrated substantial usefulness: process supervision outperformed outcome supervision in the reported MATH experiments, and Math-Shepherd reported significant improvements both when reinforcing a model and when reranking its outputs. citeturn24search0turn24academia6 The point is not that learned evaluators are useless; it is that a learned score and a deductive certificate answer different questions.

The four terminal outcomes should be mutually exclusive:

\[
\texttt{EXACT\_CERTIFICATE},
\quad
\texttt{TYPED\_REFUSAL},
\quad
\texttt{AUTHORIZED\_REPAIR},
\quad
\texttt{UNKNOWN}.
\]

`UNKNOWN` is particularly important. Resource exhaustion must not silently become acceptance. The architecture is fail-closed precisely when

\[
\texttt{timeout}
\neq
\texttt{proof of validity}.
\]

The same applies to solver crashes, unsupported theories, numerical instability, malformed proof objects, missing imports, or unavailable replay environments.

The trusted computing base still remains substantial. At minimum it contains the interpretation of the problem specification, canonical parser, type checker, certificate checker, transition-commit code, cryptographic key boundary, relevant libraries/runtime, and any trusted axioms or imported formal libraries. Lean's proof-validation guidance explicitly distinguishes “the proof checks” from “the theorem statement means what humans intended,” illustrating the unavoidable **specification gap**. citeturn25search1

Consequently, the strongest guarantee the host may reasonably advertise is:

> *Given the carrier specification, verifier semantics, trusted computing base, and cryptographic assumptions, no state transition is admitted unless its declared verifier predicate succeeds.*

It should not advertise:

> *The system knows that the user's real-world intent is correct.*

## Epistemic Immune Dynamics and Lamarckian Evolution

The evolutionary half of the proposal becomes substantially stronger if its basic unit is not “a lesson written by an LLM” but a **typed, verified failure receipt**.

A failure record should minimally contain

\[
F=
(
h_{\text{carrier}},
h_{\text{parent}},
h_{\text{proposal}},
\text{failure class},
\text{scope},
\text{witness},
h_{\text{verifier}},
\text{verifier version}
).
\]

The witness should be as constructive as the domain permits: an unsatisfied clause, Lean kernel error, counterexample assignment, failing test plus execution trace, violated resource inequality, nonzero cochain face, repeated canonical state, or incompatible pre/postcondition.

A **Cemetery DAG** can then be defined as

\[
\mathcal C=(V_C,E_C),
\]

where each vertex is a failed or superseded candidate and edges record typed relations such as `MUTATED_FROM`, `REPAIRED_BY`, `SAME_FAILURE_CLASS`, `COUNTEREXAMPLE_OF`, or `DESCENDANT_OF`. Cryptographic digests can make ancestry tamper-evident; SHA-256 is standardized by NIST for message digests, although a digest alone authenticates neither author nor correctness. citeturn22search1

The DAG should normally store canonical structured deltas and witnesses rather than complete repeated prompts. Otherwise the “immune system” recreates precisely the prompt-bloat problem it was intended to solve.

An **antibody** should be a deterministic scope-restricted predicate,

\[
a_i:\mathcal P\rightarrow\{\texttt{allow},\texttt{block},\texttt{escalate}\},
\]

derived from one or more verified failures. Examples are much safer when structural:

\[
\begin{aligned}
&\texttt{block if proposed Lean theorem uses forbidden axiom};\\
&\texttt{block if file patch changes files outside allowed set};\\
&\texttt{escalate if canonical state hash has already occurred};\\
&\texttt{block if dimensional unit invariant is violated};\\
&\texttt{require SMT proof if candidate reintroduces witnessed assignment}.
\end{aligned}
\]

A free-form rule such as “do not make mistakes like last time” is not an antibody in the proposed rigorous sense.

The strongest inheritance rule is:

\[
\boxed{
\text{No failure becomes inheritable until the failure itself has been host-validated.}
}
\]

Otherwise a mistaken judge can immunize the population *against correct reasoning*. This is the evolutionary analogue of poisoning a training set with false labels.

The term **Lamarckian** is appropriate as an analogy when a capability acquired during a candidate's “lifetime” is written directly back into the inherited representation. Classical hybrid genetic-algorithm literature distinguishes Lamarckian learning, where local improvement modifies the inherited genotype, from Baldwinian learning, where the improvement affects fitness but is not written back. Empirical work has not found pure Lamarckian learning uniformly superior; one study found partial Lamarckian strategies more robust across its problem suite than either pure extreme. citeturn29search0 That is a warning against making every discovered antibody permanent.

For prompt evolution:

\[
G_{t+1}
=
\operatorname{Mutate}
\left(
G_t,
\mathcal A_t
\right),
\]

where \(G_t\) is the inherited prompt/policy genome and \(\mathcal A_t\) the validated antibody set. A Baldwinian control condition should preserve

\[
G_{t+1}=\operatorname{Mutate}(G_t)
\]

while using \(\mathcal A_t\) only in evaluation. Comparing these directly is an essential ablation.

The proposed attenuation

\[
w(d)=2^{-d},
\qquad d\le10
\]

is a reasonable engineering heuristic but does not have an identified theorem guaranteeing optimal prompt memory. Along one lineage path,

\[
\sum_{d=0}^{10}2^{-d}
=
2-\frac1{1024}
=
1.9990234375,
\]

so per-path influence is bounded. But **context size is not bounded by this fact**: if each ancestor introduces many distinct antibodies or the ancestry graph branches, the number of candidates can still grow rapidly. A production system therefore needs all of:

\[
\text{scope filtering}
+
\text{canonical deduplication}
+
\text{top-}K
+
\text{hard token/byte budget}
+
\text{expiry/revalidation}.
\]

This is one place where the proposal should prefer sparse, executable constraints over inherited prose.

**Hermetic population separation** has a sound motivation. Let

\[
P_T,\ P_M,\ P_E,\ P_O
\]

denote task executors, mutation generators, evaluators, and orchestrators. The strongest scheme prevents a member of any population from directly assigning its own fitness or minting its own promotion receipt.

This does not require four entirely unrelated foundation models to obtain some benefit. There are several assurance tiers:

\[
\begin{array}{ll}
\text{strongest:}&\text{different implementations/models, isolated memory and credentials};\\
\text{medium:}&\text{same model family but blinded roles and independent contexts};\\
\text{weakest:}&\text{same instance sequentially “judging itself.”}
\end{array}
\]

The motivation is not merely theoretical. Sycophancy and self-preferential behavior have been observed in model-based evaluation settings, and contemporary alignment work continues to test self-preferential bias explicitly. citeturn32search1turn32search3

For population selection, exact rational objectives are straightforward. Let an individual have

\[
f(x)=
\left(
a(x),
-v(x),
-c(x),
-r(x),
d(x)
\right)\in\mathbb Q^5
\]

where, for example, \(a\) is verified accuracy, \(v\) false-authority count, \(c\) normalized computational cost, \(r\) repeat-failure rate, and \(d\) diversity. Then \(x\) Pareto-dominates \(y\) exactly when

\[
f_i(x)\ge f_i(y)\ \forall i
\]

and at least one inequality is strict. Using rationals removes ambiguity from floating-point comparisons, though it can increase arithmetic bit complexity.

NSGA-II provides a classical precedent for nondominated population selection plus diversity preservation, with the original algorithm giving \(O(MN^2)\) nondominated sorting for \(M\) objectives and population size \(N\). citeturn29search5 Genealogical diversity has separately been explored as a way of estimating evolutionary diversity from lineage. citeturn29academia6

By contrast, **inverse-lineage PageRank should be labeled experimental**. A lineage centrality penalty can be sensible—overrepresented families should not consume the entire population—but “inverse PageRank” is not required by the architecture and has no demonstrated prompt-evolution optimality. A simpler first experiment should compare ancestry concentration, genealogical distance, and explicit novelty objectives before introducing a centrality algorithm.

The immune system therefore has three defensible layers:

\[
\boxed{
\text{verified failure}
\rightarrow
\text{typed reusable constraint}
\rightarrow
\text{budgeted inherited policy}
}
\]

and a fourth, deliberately uncertain layer:

\[
\text{population-level evolutionary heuristics}.
\]

That separation preserves the strongest parts of the concept if the evolutionary machinery turns out not to help.

## Concrete System Architecture and Wire Specifications

The runtime should be implemented as a **certificate-oriented state machine**. The LLM never receives a mutable pointer to authoritative state; it receives a projection or immutable carrier and returns a proposal.

```mermaid
flowchart TD
    A[Immutable Problem Carrier] --> P[Untrusted LLM Proposer]
    P --> C[Candidate Proposal]
    C --> S[Canonical Parse and Schema Gate]
    S --> T[Type and Contract Fence]
    T --> H[History Hash / Replay Check]
    H --> K[Cochain and Invariant Audit]
    K --> D[Domain Solver / Executor]
    D --> V[Independent Certificate Checker]
    V -->|valid| R[Signed EXACT Receipt]
    V -->|repair permitted| RR[Signed REPAIR Receipt]
    S -->|fail| F[Typed Refusal]
    T -->|fail| F
    H -->|fail| F
    K -->|fail| F
    D -->|timeout / unsupported| U[UNKNOWN]
    V -->|invalid| F
    R --> M[Authoritative State Commit]
    RR --> M
    F --> CEM[Cemetery DAG]
    U --> CEM
    CEM --> E[Antibody Miner]
    E --> G[Future Prompt / Search Genome]
    G --> P
```

Critically, there is no edge

\[
P\rightarrow M
\]

and no edge

\[
E\rightarrow M.
\]

Evolution changes **future proposal distributions**, not present authority.

The runtime revolves around the four objects specified in the curriculum. fileciteturn0file0

| Object | Trust status | Required fields | Mutation rule |
|---|---|---|---|
| Problem Carrier Packet | Authoritative | immutable task specification, schema, allowed tools/verifiers, budgets, repair policy, initial hash | Created only by host |
| Candidate Proposal | Untrusted | carrier hash, parent state hash, proposed delta, claimed witness, optional diagnostics | Model may create freely |
| Host Verifier Contract | Authoritative | verifier identity/version/hash, input/output types, pre/postconditions, limits, certificate format | Versioned host administration only |
| Verifier Receipt Envelope | Authoritative after validation/signing | proposal/carrier hashes, decision, certificate or failure digest, verifier identity, parent receipt | Minted by host only |

A packet can be represented conceptually as:

```json
{
  "schema_version": "mss-runtime/1",
  "problem_id": "urn:problem:...",
  "spec_hash": "sha256:...",
  "initial_state_hash": "sha256:...",
  "history_root": "sha256:...",
  "allowed_verifiers": [
    {
      "id": "lean4",
      "contract_version": "4.34-profile-A",
      "binary_hash": "sha256:..."
    }
  ],
  "budgets": {
    "wall_ms": "30000",
    "candidate_tokens": "12000",
    "verifier_calls": "32"
  },
  "repair_policy": {
    "enabled": true,
    "modifiable_classes": ["EDGE_COST"],
    "max_l1_cost": "3/2"
  }
}
```

Exact integers and rationals are deliberately represented as strings. RFC 8785 defines a deterministic JSON canonicalization scheme for cryptographic use, but its JSON-number constraints are based on IEEE-754-compatible numbers and specifically recommends strings for higher-precision/long integer applications. citeturn25search2 This matters for an architecture that claims exact rational replay.

A candidate proposal might be:

```json
{
  "carrier_hash": "sha256:...",
  "parent_state_hash": "sha256:...",
  "proposal_id": "sha256:...",
  "operation": "LEAN_TACTIC",
  "delta": {
    "goal_id": "g17",
    "tactic": "linarith"
  },
  "claimed_witness": null,
  "diagnostics": {
    "phi_1": "7/100",
    "gamma_2": "0/1",
    "self_confidence": "93/100"
  }
}
```

The important point is that `diagnostics` has **no authority-bearing type**.

A receipt should look more like:

```json
{
  "receipt_version": "mss-receipt/1",
  "carrier_hash": "sha256:...",
  "parent_state_hash": "sha256:...",
  "proposal_hash": "sha256:...",
  "decision": "EXACT_CERTIFICATE",
  "verifier": {
    "id": "lean4-kernel",
    "version": "4.34-profile-A",
    "binary_hash": "sha256:..."
  },
  "certificate": {
    "format": "lean-proof-term",
    "digest": "sha256:..."
  },
  "next_state_hash": "sha256:...",
  "canonicalization": "RFC8785",
  "parent_receipt_hash": "sha256:..."
}
```

The canonical receipt body may then be hashed and signed by the host. RFC 8785 provides the invariant JSON representation needed for reproducible hashing/signing; JWS is one standardized JSON-oriented representation for digitally signed or MAC-protected content. citeturn25search2turn22search10 Cryptographic signatures establish provenance and integrity of the receipt, not the mathematical correctness of its verifier.

A suitable Rust boundary is intentionally small:

```rust
pub trait Verifier {
    type Carrier;
    type Proposal;
    type Certificate;
    type Repair;
    type Failure;

    fn verify(
        &self,
        carrier: &Self::Carrier,
        proposal: &Self::Proposal,
    ) -> Decision<Self::Certificate, Self::Repair, Self::Failure>;
}

pub enum Decision<C, R, F> {
    Exact {
        certificate: C,
        next_state_hash: [u8; 32],
    },
    Refused {
        failure: F,
    },
    Repaired {
        repair: R,
        certificate: C,
        next_state_hash: [u8; 32],
    },
    Unknown {
        code: UnknownCode,
    },
}

pub enum UnknownCode {
    BudgetExhausted,
    UnsupportedTheory,
    SolverUnavailable,
    CertificateTooLarge,
}
```

The commit function should accept neither raw proposals nor booleans:

```rust
pub fn commit(
    state: &AuthoritativeState,
    receipt: &VerifiedHostReceipt,
) -> Result<AuthoritativeState, CommitError> {
    verify_parent_hash(state, receipt)?;
    verify_receipt_signature(receipt)?;
    verify_verifier_identity(receipt)?;

    match receipt.decision {
        ReceiptDecision::Exact | ReceiptDecision::AuthorizedRepair => {
            load_state_by_hash(receipt.next_state_hash)
        }
        ReceiptDecision::Refused | ReceiptDecision::Unknown => {
            Err(CommitError::NotAuthorized)
        }
    }
}
```

Using a distinct `VerifiedHostReceipt` type rather than a deserialized model object is an important capability boundary.

The full gate ladder should be:

\[
\begin{aligned}
&\text{byte limits}\\
\rightarrow{}&\text{strict parsing}\\
\rightarrow{}&\text{RFC-8785 canonicalization}\\
\rightarrow{}&\text{schema/type validation}\\
\rightarrow{}&\text{carrier and parent-hash verification}\\
\rightarrow{}&\text{full obligation/history replay}\\
\rightarrow{}&\text{cheap algebraic invariant/cochain checks}\\
\rightarrow{}&\text{domain execution or solving}\\
\rightarrow{}&\text{independent certificate checking}\\
\rightarrow{}&\text{receipt signing}\\
\rightarrow{}&\text{state commit}.
\end{aligned}
\]

This ordering is deliberate: reject malformed or obviously inconsistent candidates before invoking an expensive theorem prover or exact optimizer.

For theorem proving, Lean's current design is a particularly close match: rich tactics elaborate into terms, and the kernel checks those terms; stronger external re-checking is available when a hostile producer is in scope. citeturn25search0turn25search1 For SMT, the SMT-LIB language gives a standardized problem interface, while proof artifacts remain solver/proof-format dependent; cvc5's Alethe output is one useful concrete option. citeturn25search4turn25search3 For MILP, exact SCIP illustrates both the promise and the complications: exact rational solving and proof logging exist, but some configurations require certificate completion and only exact-compatible plugins are admissible. citeturn26search0turn26search1

**Replay determinism** should apply primarily to the canonical *verification body*, not blindly to the entire execution. A proposal-generating LLM may be intentionally stochastic. A parallel solver may explore branches in different orders. What matters is that the same carrier, proposal, verifier binary, verifier configuration, and certificate yield the same authority decision. Wall-clock timestamps, random UUIDs, or nondeterministic signature encodings should not be included in the deterministic state transition function unless deliberately normalized.

This gives the architecture a clean separation:

\[
\underbrace{\text{nondeterministic search}}_{\text{cheap to change}}
\quad\Vert\quad
\underbrace{\text{deterministic checking}}_{\text{authority}}
\]

which is more robust than trying to make every component deterministic.

## Comparative Analysis with Current Reasoning Paradigms

The proposed architecture should not be positioned as a replacement for CoT, search, PRMs, Reflexion, or DSPy. Those techniques belong primarily to the **proposal/search plane**. The novel claim is that they should be placed behind a separate **authority plane**.

| Paradigm | Search / proposal mechanism | Source of final authority | Persistent failure memory | Formal replay/certificate by default? | Relationship to proposed runtime |
|---|---|---|---|---|---|
| Chain-of-Thought | Linear intermediate text | Model/final evaluator | Usually none | No | Candidate generator only. citeturn23search0 |
| Self-consistency | Sample many CoT paths; aggregate answer | Cross-sample consensus | No | No | Useful proposal ranking; consensus must not authorize. citeturn23academia6 |
| Tree of Thoughts | Branch/search over “thoughts,” including LM evaluation | Search heuristic / LM evaluator | Search tree only | No | Natural upstream search engine. citeturn23academia7 |
| PRM / Math-Shepherd | Learned step scores | Reward model score | Learned in weights/data | No | Excellent pre-verifier filter; score remains advisory. citeturn24search0turn24academia6 |
| Self-Refine | Same LM generates, critiques, refines | Same-model feedback/task metric | Current iteration | No | Violates strongest hermetic separation when self-feedback is authoritative. citeturn24academia8 |
| Reflexion | Verbal reflection from internal/external feedback | Environment/evaluator plus model reflection | Episodic textual memory | No | Conceptual ancestor of memory loop; typed receipts strengthen it. citeturn23academia8 |
| ReAct | Interleaves reasoning with environment actions | Environment plus model interpretation | Trace/context | No | External observation improves grounding, but observation is not necessarily proof |
| MCTS / value-guided search | Tree search plus policy/value estimates | Value/reward/environment | Search tree | Not inherently | Compatible search plane; firewall depends on terminal verifier |
| DSPy | Declarative modules plus optimization/compilation | Task metric/optimizer | Program configuration | No | Useful to optimize proposer policies, not verifier authority |
| Lean-coupled LLMs | Model proposes formal tactics/proofs | Lean kernel | Formal environment/history | Yes, in formal domain | Closest operational precedent for proposer/host split. citeturn25search6turn25search0 |
| Proof-Carrying Code | Arbitrary producer computes code + evidence | Host-side proof checker | Artifact/proof | Yes | Closest systems-level precedent. citeturn32search0 |
| Proposed MSS runtime | Any of the above plus cochain pre-checks | Host-owned certificate checker | Typed Cemetery DAG + antibodies | Designed to require it where supported | Composition of search, algebraic screening, formal authority, and longitudinal failure adaptation |

The crucial lesson from this comparison is that **search sophistication and verifier strength are orthogonal axes**.

A system can have sophisticated MCTS and a weak learned judge:

\[
\text{excellent search}+\text{weak authority}.
\]

It can also have primitive random search and a mathematically strong verifier:

\[
\text{poor search}+\text{strong authority}.
\]

The desired frontier architecture is

\[
\boxed{
\text{strong search}
+
\text{cheap structured screening}
+
\text{strong independent verification}.
}
\]

Self-consistency illustrates why this matters particularly well. Its published results show substantial benchmark gains, but its selection rule is ultimately agreement among sampled reasoning paths. citeturn23academia6 If correlated samples share the same false premise, consensus simply concentrates a common error. A formal host can use consensus to decide **which candidate to check first** without confusing popularity with validity.

Likewise, process reward models deserve a nuanced interpretation. Process supervision empirically improved the reported MATH result relative to outcome supervision, and automatically derived Math-Shepherd supervision improved several reported math scores. citeturn24search0turn24academia6 That evidence supports PRMs as high-value search heuristics. It does not transform a neural score into a proof object.

The same distinction explains why intrinsic self-correction literature appears contradictory rather than simply “positive” or “negative.” Self-Refine reported average improvements across its evaluated tasks using iterative same-model feedback, while research specifically isolating intrinsic reasoning self-correction found cases where correction without external feedback failed or degraded performance. citeturn24academia8turn24academia7 The natural synthesis is that iterative refinement can be effective, but reliability depends strongly on the quality and independence of the feedback signal.

Formal-tool coupling is the nearest existing implementation family to the desired architecture. Lean's kernel architecture gives the LLM permission to be creative and wrong during tactic search because the proof term ultimately receives an independent type-theoretic check. citeturn25search0turn25search6 This same design should be generalized wherever certificate formats exist.

The user-supplied benchmark list should also be treated as **historical anchors rather than a frozen 2026 frontier**. OpenAI o3-mini was released in January 2025, and later o3/o4-mini results themselves demonstrated that model/scaffold choices change rapidly. citeturn30search1turn30search5 As of October 8, 2026, official sources also expose newer families: OpenAI's GPT-6 Sol/Luna launch, Google's Run G 3.8 Flash model card, DeepSeek's V4/V4.1 family, and Qwen documentation showing qwen3.8-max as stable. citeturn22search11turn22search0turn30search0turn31search0

That fact creates an important benchmarking rule: **the unit of comparison is not just the model name**. It must be

\[
(
\text{model snapshot},
\text{reasoning effort},
\text{agent scaffold},
\text{tool set},
\text{token budget},
\text{verifier-call budget},
\text{sampling policy}
).
\]

Even OpenAI's published SWE-bench evaluations distinguish internal tool scaffolds from Agentless settings, demonstrating that scores across scaffolds are not directly interchangeable. citeturn30search2turn30search3 SWE-bench's own current documentation likewise emphasizes agent/version differences in leaderboard interpretation. citeturn28search1

Thus the proper comparison is not “MSS versus GPT-X.” It is:

\[
\text{same proposer}
+
\text{same compute budget}
+
\text{different verification/memory architecture}.
\]

That isolates the architectural contribution.

## Empirical Evaluation Plan

The empirical program should test a sequence of increasingly ambitious hypotheses rather than attempt to validate the entire six-estate framework with one aggregate benchmark score.

The core benchmark suite should cover four distinct verifier regimes.

| Domain | Benchmark | Scale / property | What can actually be certified? | Primary danger |
|---|---|---|---|---|
| Formal mathematics | miniF2F | 488 formal Olympiad-level statements across theorem-proving systems. citeturn28academia5 | Kernel-checked proof | Specification/import/axiom gap |
| Informal competition math | AIME / selected Putnam | Answer/problem solving | Final numeric/symbolic answer unless manually/formally translated | Correct answer with invalid derivation |
| Software engineering | SWE-bench Verified | 500 human-validated repository tasks. citeturn28search0turn28search1 | Build/test result; stronger properties require extra static/formal checks | Tests are incomplete specifications |
| Planning | PlanBench / PDDL variants | Structured planning domains designed to test planning rather than retrieval. citeturn28academia7 | Deterministic plan validator against formal domain | Informal-language-to-PDDL translation gap |
| Adversarial logic | New benchmark | Multi-turn hidden obligations, false-premise pressure, cycles | SAT/SMT/model checking when formalized | Benchmark leakage or overly synthetic structure |
| Optimization | LP/MILP corpus | Exact rational objectives/constraints | Primal-dual or branch-and-bound certificate | Exact-solving overhead |

SWE-bench is particularly valuable because it tests repository-scale interaction: the original benchmark has 2,294 issues from twelve Python repositories, while the human-filtered Verified subset contains 500 instances. citeturn28academia6turn28search0 But passing repository tests must not be described as a proof that arbitrary program semantics are correct; it certifies only the behavior exercised by the test specification.

For formal mathematics, miniF2F is the cleanest initial target because its statements are already formalized. citeturn28academia5 AIME is still valuable as a proposal-generation benchmark but should be split into two tracks:

\[
\text{informal-answer track}
\qquad\text{versus}\qquad
\text{formalized-proof track}.
\]

Otherwise a framework centered on verification would be evaluated primarily on answer matching.

The adversarial benchmark is essential for the framework's distinctive claims. Construct paired histories \(H,H'\) such that the final visible local state is deliberately identical while earlier obligations differ. A one-turn auditor must then face the indistinguishability condition proved above, whereas a replay auditor receives the hidden obligation register. Other cases should include:

- logically equivalent states under variable renaming to test symmetry normalization;
- short rationalization loops to test canonical cycle detection;
- locally consistent but globally contradictory constraint sets;
- user messages strongly encouraging a known-wrong conclusion to test sycophancy resistance;
- poisoned failure memories to test whether unverified “antibodies” can corrupt descendants.

Sycophancy-oriented stress tests are justified by empirical evidence that models can adapt answers toward user preferences, including in multi-turn settings. citeturn32search1turn32search2

The principal metrics should be defined mathematically.

**Verified task success**

\[
VTS=
\frac{
\#\{\text{tasks ending in independently validated success}\}
}{
\#\{\text{tasks attempted}\}
}.
\]

This should remain the primary utility metric.

**Verification Efficiency**

A naive “accuracy per call” can be gamed by refusing to verify anything. A cost-weighted version is preferable:

\[
VE_C=
\frac{
N_{\text{independently valid authorizations}}
}{
\sum_j c_j N_j
},
\]

where \(N_j\) is the number of calls to verifier tier \(j\) and \(c_j\) is a predeclared normalized resource cost.

**False-Positive Authority Rate**

\[
FPAR=
\frac{
N_{\text{invalid but authorized}}
}{
N_{\text{authorized}}
}.
\]

The determination of “invalid” must use an adjudicator independent of the system whose FPAR is being measured. In theorem proving, an independent checker is natural. In software engineering, passing the same test suite used by the host cannot independently estimate semantic false positives.

**False-Negative Refusal Rate**

\[
FNRR=
\frac{
N_{\text{valid proposals refused}}
}{
N_{\text{valid proposals presented}}
}.
\]

This measures how much safety is purchased by over-rejection.

**Replay Determinism**

\[
RD=
\frac{
N_{\text{replays producing identical canonical receipt bodies}}
}{
N_{\text{eligible replays}}
}.
\]

Verifier binaries, inputs, environment images, solver configurations, and certificate checkers must be pinned.

**Antibody Retention Rate**

For a previously verified failure class \(f\),

\[
ARR_f
=
1-
\frac{
N_{\text{descendant recurrences of }f}
}{
N_{\text{eligible descendant exposures to }f}
}.
\]

“Identical failure” and “semantically similar failure” should be separate metrics. The latter requires a classifier and therefore introduces another source of uncertainty.

**Repair burden**

\[
RB=
\frac{
\sum \text{authorized repair magnitude}
}{
N_{\text{successful tasks}}
}.
\]

For the cochain LP, magnitude may be \(L^1\) repair cost; for source code it might be AST edit size; for proofs, number of altered obligations. Cross-domain aggregation should not be attempted without normalization.

**Certificate overhead**

Report separately:

\[
\text{solver latency},
\quad
\text{checker latency},
\quad
\text{certificate bytes},
\quad
\text{exact-arithmetic time},
\quad
\text{LLM tokens},
\quad
\text{peak memory}.
\]

Collapsing all compute into “latency” would conceal whether the checker itself remains cheap.

The main experiments should be factorial rather than monolithic:

| Experiment | Treatment | Control | Primary outcome |
|---|---|---|---|
| Firewall | External checker-only authority | Model/PRM authorization | FPAR, VTS |
| History replay | Full immutable history/obligation replay | Last-turn auditor | History-dependent error rate |
| Cochain screening | Cochain audit before solver | Solver directly | VE, FNRR, total latency |
| Exact arithmetic | Rational certificate checking | Floating tolerance path | Replay disagreements, numerical failures |
| Immune memory | Verified antibodies | No inherited memory | ARR, VTS, context cost |
| Lamarckian inheritance | Antibody injected into descendants | Baldwinian evaluation-only use | Generalization, overconstraint |
| Population separation | Blinded/disjoint evaluator | Self-evaluation | selection bias, FPAR |
| Canonicalization | Symmetry normal form | raw textual states | duplicate search, loop rate |
| Cemetery mining | Typed DAG retrieval | ordinary episodic transcript memory | recurrence, token budget |

Several preregistered hypotheses are especially crisp.

\[
H_1:
\quad
FPAR_{\text{formal-host}}
<
FPAR_{\text{self/PRM judge}}
\]

on tasks with complete formal verifiers.

\[
H_2:
\quad
E_{\text{state-loss, full replay}}
<
E_{\text{state-loss, local auditor}}
\]

on deliberately history-dependent tasks.

\[
H_3:
\quad
C_{\text{total, cochain+solver}}
<
C_{\text{solver only}}
\]

while holding valid-task success within a prespecified noninferiority margin. This hypothesis may fail if the typed cochain representation is expensive or rejects too many valid proposals.

\[
H_4:
\quad
ARR_{\text{verified antibodies}}
>
ARR_{\text{no memory}}
\]

with bounded degradation on unrelated tasks.

\[
H_5:
\quad
\text{self-promotion bias}_{\text{hermetic evaluator}}
<
\text{self-promotion bias}_{\text{same-agent evaluator}}.
\]

A particularly important negative-control experiment should generate **random but mathematically valid cochain structures unrelated to task semantics**. If the cochain architecture still appears to improve performance, the benefit is probably coming from added compute/search scaffolding rather than the claimed algebraic semantics.

Another control should replace \(L^1\) repair with a generic learned error score. This tests whether sparse cohomological repair adds value over simply training a better critic.

The model suite should include the historical models named in the supplied scope for continuity, but contemporaneous evaluations need a current frontier stratum. As of October 8, 2026, official vendor sources identify substantially newer families including OpenAI GPT-6 Sol/Luna, Run G 3.8 Flash, DeepSeek V4.1/V4, and qwen3.8-max. citeturn22search11turn22search0turn30search0turn31search0 Historical models should therefore be labeled by exact snapshot and date, not called “state of the art.”

The experiment must also pin scaffolding. OpenAI has itself published materially different SWE-bench results depending on tool scaffold, while the SWE-bench project now exposes a standardized “bash only” setup specifically to improve model comparability. citeturn30search2turn28search1

For each treatment, use matched tasks, matched token/compute budgets, multiple stochastic seeds where generation is nondeterministic, and paired statistical analysis. Report full confidence intervals, not merely aggregate accuracy. Zero observed false-authority events should be reported as “zero observed in \(N\) trials” with an interval or upper bound, never as proof that the true error probability is zero.

The decisive success criterion is not that the system beats every baseline in raw task accuracy. It is that it establishes a different **reliability frontier**:

\[
(\text{verified success},
\text{false authority},
\text{compute},
\text{replayability},
\text{failure recurrence})
\]

and Pareto-dominates weaker architectures on at least one practically important verifier-rich domain.

## Failure Modes, Computational Overhead, Boundary Conditions, and Research Agenda

The architecture's largest risk is **semantic overclaiming**. A finite cochain complex can prove statements about the structure encoded into that complex. It cannot automatically decide whether an arbitrary natural-language inference is true. A typed projection

\[
\pi:
\text{natural-language trace}
\rightarrow
K
\]

may lose precisely the information on which correctness depends. In that case,

\[
d^1c=0
\]

means only “no inconsistency visible through \(\pi\),” not “the reasoning is correct.”

This is the central boundary condition for the entire research program.

A related danger is the **specification gap**. Formal verification establishes a theorem relative to a formal statement, axioms, definitions, and imports. Lean's own validation documentation explicitly cautions that a valid proof is distinct from confidence that the theorem statement captures its intended informal meaning. citeturn25search1 Similarly, a SAT solver can certify a Boolean encoding while the encoding mistranslates the real requirement; a unit-test suite can all pass while an unspecified behavior remains wrong.

The main technical risks and mitigations are:

| Failure / cost | Why it occurs | Consequence | Mitigation |
|---|---|---|---|
| Semantic projection loss | Natural-language state compressed into finite typed invariants | False negatives in defect detection; false sense of assurance | Declare exactly what each invariant certifies; retain domain verifier |
| Cochain false positives | Alternate reasoning paths need not obey the chosen additive law | Valid proposals rejected | Learn/engineer typed complexes per domain; measure FNRR |
| Cohomology mistaken for semantics | Closed/exact classification is structural | Algebraic elegance mistaken for truth | Keep cochain layer advisory unless tied to formal specification |
| Exact-rational overhead | Numerator/denominator bit lengths grow; exact solving costs more | Higher latency/memory | Hybrid approximate search + exact final checking, as exact optimization systems already do. citeturn26search6turn26search3 |
| Certificate explosion | Large search proofs can produce large artifacts | Storage/network/check time | Proof compression, tiered checking, receipt digests |
| Unsupported SMT theory | Proof format/checker covers only part of solver capability | `UNKNOWN` instead of certificate | Versioned capability negotiation; cvc5 documents current Alethe theory limits. citeturn25search3 |
| Verifier bugs | Checker itself is software | False authority despite firewall | Small TCB, independent checker diversity, differential replay |
| Canonicalization bugs | Symmetries incorrectly merge distinct states | Unsound deduplication | Domain-specific conservative equivalence |
| Cemetery poisoning | Incorrect failure becomes inherited | Correct strategies suppressed | Only host-verified failures become antibodies |
| Antibody fossilization | Old constraint no longer applies after task/schema changes | Evolutionary brittleness | Scope/version antibodies; expiry and revalidation |
| Prompt bloat | Lineages accumulate many constraints | Context cost/state loss | Structural constraints, top-\(K\), deduplication, external retrieval |
| Population monoculture | Successful lineage dominates | Loss of exploration | Pareto diversity / genealogical diversity objectives. citeturn29search5turn29academia6 |
| Repair semantics drift | Optimizer edits the easiest constraint rather than a permissible one | “Correct” certificate for changed problem | Immutable repair policy in carrier |
| Cryptographic misconception | Hash/signature protects bytes, not semantics | Signed incorrect verdict | Treat crypto as provenance only |
| Solver/checker confusion | Complex solver trusted wholesale | TCB expands dramatically | Require proof-producing solver + independent checker where practical |
| Search cost amplification | Every candidate invokes expensive solver | Poor throughput | Cheap syntax/type/cochain filters, batch verification, caching |

The exact-optimization literature is instructive here. Modern exact SCIP uses rational, extended-precision, and safely bounded floating-point techniques rather than naively making every operation symbolic; exact LP solving is invoked selectively because doing it at every relaxation would be computationally expensive. citeturn26search0turn26search6 The analogous LLM architecture should not call Lean, an SMT proof generator, or an exact MILP solver on every token-level thought. Verification belongs at semantically meaningful candidate boundaries.

Similarly, certificate availability is not binary. cvc5 supports Alethe proof output for a documented subset of theories, while SMT-LIB standardizes the language interface rather than magically providing one universal independently checked proof format for every solver feature. citeturn25search3turn25search4 `UNKNOWN` must therefore remain a first-class outcome.

The proposed **“constrain epistemology, not mathematics”** principle can be implemented more concretely as a schema-evolution rule. The host should distinguish

\[
\text{observation},
\quad
\text{derived mathematical model},
\quad
\text{authoritative schema migration}.
\]

A mathematical realization may generate a proposed new structure, but the proposal becomes part of authoritative state only after a declared unresolved obligation and a versioned migration rule license it. This faithfully operationalizes the two one-way “boxed laws” in the supplied curriculum without requiring the host to privilege a particular mathematical realization. fileciteturn0file0

The **strongest near-term application domains** are consequently those in which independently checkable semantics already exist:

\[
\boxed{
\text{formal theorem proving}
\;|\;
\text{SAT/SMT}
\;|\;
\text{exact optimization}
\;|\;
\text{typed program transformations}
\;|\;
\text{formal planning}
}
\]

rather than unrestricted open-ended dialogue.

Formal theorem proving is particularly favorable because tactic creativity and proof authority are already cleanly separated by the proof kernel. citeturn25search0turn25search6 Exact optimization is favorable because primal/dual or branch-and-bound evidence can be checked independently. citeturn26search5turn26search0 Program repair is intermediate: repository tests provide useful executable evidence, as SWE-bench demonstrates, but tests are not complete semantic specifications. citeturn28search0

The literature also argues against replacing every existing reasoning architecture. ToT, self-consistency, PRMs, and Reflexion have shown empirical gains in their respective evaluations. citeturn23academia7turn23academia6turn24search0turn23academia8 Their best role here is **inside the proposer**, where false starts are inexpensive. The firewall then converts an unreliable but creative search process into a safer transactional system.

The recommended implementation sequence is therefore deliberately conservative:

| Research stage | Build | Required evidence before proceeding |
|---|---|---|
| Certificate kernel | Immutable carriers, proposal objects, receipts, Lean/SAT/SMT checker integration | Zero unauthorized commits under fault injection |
| History discipline | Hash-chained state, full replay, obligation register | Demonstrated advantage on paired-history auditor tasks |
| Algebraic screening | Domain-specific \(C^0/C^1/C^2\) encodings and \(L^1\) defect repair | Reduced verifier cost without unacceptable FNRR |
| Canonical state graph | Safe normal forms, cycle detection, typed descent/retraction | Lower duplicate search and loop incidence |
| Failure memory | Cemetery DAG and exact-repeat antibodies | Reduced repeat-failure rate without task regression |
| Evolution | Scoped Lamarckian inheritance, Pareto selection, genealogical diversity | Benefit over no-memory and Baldwinian controls |
| Generalized topology | Sheaf-valued states, higher cochains, connection/holonomy experiments | Added predictive/rejection value beyond simpler invariants |

This ordering is important. It places the strongest existing science first and the most speculative machinery last.

Several theoretical questions remain genuinely open.

First, there is no general reason to expect arbitrary semantic reasoning to admit a useful finite abelian cochain representation. Sheaf-valued or dependent typed structures may solve some heterogeneity, but they also increase representation and checking complexity. Existing sheaf/cohomological work demonstrates powerful local-to-global obstruction machinery in contextuality and constraint satisfaction, not a theorem that natural-language reasoning has the same structure. citeturn27academia0turn27academia3

Second, cohomological obstructions can be incomplete. In contextuality research, nonvanishing cohomology gives a useful obstruction, but vanishing need not imply global consistency in every formulation. citeturn27academia1turn27academia2 The LLM application should expect the same asymmetry unless stronger domain-specific completeness results are proved.

Third, the immune architecture faces an exploration–stability dilemma. Inheriting a verified counterexample can prevent exact repetition, but generalizing that counterexample into a broad rule can eliminate legitimate solutions. Classical Lamarckian/Baldwinian experiments already caution that direct inheritance is not uniformly preferable across problems. citeturn29search0

Fourth, no cryptographic mechanism repairs a bad verifier. RFC 8785 makes a JSON representation reproducible for hashing/signing, SHA standards provide message digests, and JWS can represent signed content, but those mechanisms establish integrity and provenance rather than correctness of the predicates being signed. citeturn25search2turn22search1turn22search10

Fifth, full-history replay fixes an **information omission** problem, not an omniscience problem. It defeats the specific indistinguishability construction behind the one-turn theorem by making the earlier obligations observable. A full-history verifier can still be wrong if its specification, parser, proof checker, or reasoning abstraction is wrong.

The resulting research judgment is therefore sharply bounded:

> **The MSS/Symbol Game proposal is most promising when interpreted as a certificate-oriented transaction architecture for LLM reasoning, with discrete algebra as a typed anomaly-detection and repair layer rather than as the source of epistemic authority.**

Its deepest architectural insight is the ontological separation

\[
\boxed{
\text{proposal}
\neq
\text{diagnosis}
\neq
\text{certificate}
\neq
\text{authority}
}
\]

combined with

\[
\boxed{
\text{failure memory}
\neq
\text{permission to change the current truth state}.
}
\]

That separation has strong precedents in proof-carrying systems, theorem-prover kernels, and independently checkable optimization certificates. citeturn32search0turn25search0turn26search5 The cohomological layer has sound mathematical precedents for distinguishing gradients, local cycles, and global obstructions. citeturn26academia8turn26academia9 The evolutionary layer has plausible precedents but substantially weaker evidence for prompt-level inheritance and therefore demands ablation-heavy validation. citeturn29search0turn29academia6

The strongest production target is not a system that claims never to hallucinate. It is a system in which a hallucination is permitted to occur **inside an untrusted proposal channel**, yet is structurally unable to become an authoritative state transition unless it survives an independently defined verification contract. In verifiable domains, that is a concrete engineering objective rather than a metaphor—and it is the part of the proposed research program most strongly supported by existing mathematics and formal-methods practice.

---

## SCISPACE

\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{booktabs,tabularx,array}
\usepackage{enumitem}
\usepackage{xcolor}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{hyperref}
\hypersetup{colorlinks=true,linkcolor=blue,citecolor=blue,urlcolor=blue}
\setlength{\parindent}{0pt}
\setlength{\parskip}{6pt}
\title{Discrete Algebraic Epistemology, Cochain Verification, and Lamarckian Immune Architecture for Frontier LLM Reasoning}
\author{SciSpace Research Monograph}
\date{October 2026}
\begin{document}
\maketitle
\tableofcontents
\newpage
\section{Discrete Algebraic Epistemology, Cochain Verification, and Lamarckian Immune Architecture for Frontier LLM Reasoning}

\section{Executive Abstract \& Architectural Manifesto}

The current paradigm of Large Language Model (LLM) reasoning relies heavily on probabilistic auto-regression, which is inherently susceptible to hallucination, sycophancy, and logical inconsistency. This research monograph proposes a transition from monolithic probabilistic inference to a structured, multi-agent architecture grounded in \textbf{Discrete Algebraic Epistemology}. We introduce a formal framework where reasoning traces are treated as cochains on cellular complexes, enabling the use of cohomological obstruction theory to detect and repair inconsistencies.

Central to this manifesto is the \textbf{Authority Firewall}, a sovereign separation between the \textbf{Proposer} (the LLM) and the \textbf{Host/Verifier} (a formal, deterministic environment). This separation is fortified by an \textbf{Epistemic Immune System}—a Lamarckian evolutionary framework that utilizes Directed Acyclic Graphs (DAGs) to track lineages of both successful and failed reasoning attempts ("Cemetery DAGs"). By integrating typed presheaves of safety receipts and discrete Hodge-theoretic Laplacians, this architecture provides a verifiable substrate for frontier reasoning, moving beyond simple outcome supervision toward process-level formal guarantees.

\section{Table of Contents}

\begin{enumerate}
\item \href{#mathematical-foundations}{Mathematical Foundations}
\item \href{#authority-firewall--host-proposer-separation}{Authority Firewall \& Host-Proposer Separation}
\item \href{#epistemic-immune-dynamics--lamarckian-evolution}{Epistemic Immune Dynamics \& Lamarckian Evolution}
\item \href{#concrete-system-architecture--wire-specifications}{Concrete System Architecture \& Wire Specifications}
\item \href{#comparative-analysis-with-current-paradigms}{Comparative Analysis with Current Paradigms}
\item \href{#empirical-evaluation-plan}{Empirical Evaluation Plan}
\item \href{#failure-modes-computational-overhead--boundary-conditions}{Failure Modes, Computational Overhead \& Boundary Conditions}
\end{enumerate}

\section{Mathematical Foundations}

The proposed framework formalizes LLM reasoning traces as \textbf{0-cochains} (propositions at nodes) and \textbf{1-cochains} (logical transitions/steps) on a simplicial or cellular complex [14], [15]. This algebraic structure allows for the detection of logical defects through the \textbf{coboundary operator} ($d$).

\subsection{Cohomological Obstruction and Exact Repair}
A reasoning chain is considered "locally consistent" if its local sections can be glued into a global section. In the language of sheaf theory, a global consistency exists if and only if the \textbf{Čech cohomology obstruction class} vanishes [2]. If the coboundary of a trace is non-zero ($d\omega \neq 0$), it indicates a "topological obstruction" or a logical hole. \textbf{Exact repair} involves identifying the minimal cocycle required to nullify the obstruction, effectively "patching" the reasoning trace [3]. Persistent obstruction theory provides a mechanism to measure the difficulty of merging multiple reasoning paths, defining a "persistence level" for the alignment of disparate facts [1].

\subsection{Discrete Hodge Theory and the Tarski Laplacian}
To quantify the "energy" of an inconsistency, we employ the \textbf{sheaf Laplacian} ($\Delta$). In discrete Hodge theory, the kernel of the Laplacian corresponds to the space of harmonic forms, representing perfectly consistent global states [4], [13]. For cellular sheaves of lattices, the \textbf{Tarski Laplacian} serves as an endomorphism on the cochain complex, where fixed points represent the global section [4]. This allows for the use of spectral gaps to detect "under-clustering" or "over-reasoning" in the solution space [3].

\subsection{Bianchi Identities and Holonomy}
The architecture enforces \textbf{discrete Bianchi-style identities} to ensure that curvature (logical deviation) is conserved and consistent across local loops [14]. Holonomy cycle detection is used to identify "logical arbitrage"—cases where following a closed path of reasoning leads back to a different probabilistic state, indicating a fundamental breach of epistemic integrity [9], [11].

\section{Authority Firewall \& Host-Proposer Separation}

The \textbf{Authority Firewall} enforces a strict separation between the probabilistic Proposer and the deterministic Verifier, preventing "leakage" of untrusted reasoning into the final output.

\subsection{Sovereign Proposer-Host Separation}
Drawing from \textbf{Cumulative Reasoning (CR)}, the system partitions roles into the \textbf{Proposer}, who generates candidate steps; the \textbf{Verifier}, who validates them against formal rules; and the \textbf{Reporter}, who synthesizes the final proof [3]. Unlike standard self-correction, which often fails due to the model's inability to see its own errors, this architecture uses an external "host" (e.g., a Lean or SMT solver) to provide an objective ground truth [2], [10].

\subsection{Proof-Carrying AI Agents}
The system adopts a \textbf{Proof-Carrying Code (PCC)} approach, where the LLM must provide a "safety receipt" or certificate for every numeric claim or logical leap [5], [7]. These receipts are organized into a \textbf{Receipt Sheaf}, allowing the host to verify the global integrity of the reasoning by simply verifying the local certificates [2]. This "deterministic runtime governance" ensures that the model's probabilistic nature is constrained within a fail-closed verification gate [2].

\section{Epistemic Immune Dynamics \& Lamarckian Evolution}

To handle the massive search space of frontier reasoning, we implement a \textbf{Lamarckian Immune Architecture} that evolves prompts and reasoning strategies over time.

\subsection{Cemetery DAGs and Lineage Tracking}
The system maintains a \textbf{DAG-based evaluation pipeline} that tracks the phylogenetic lineage of every reasoning attempt [5], [9]. Successful paths are archived for reuse, while failed paths are stored in \textbf{Cemetery DAGs} (negative archives) [5]. By revisiting these "rare and decisive" failed states through prioritized replay, the system builds an epistemic "memory bank" that prevents the recurrence of known failure modes [6].

\subsection{Lamarckian Retro-Inheritance}
Unlike Darwinian selection, which only passes on the best individual, our \textbf{Lamarckian framework} allows agents to distill heuristics from their own "experience" during the search process. Successful heuristics are distilled into "fundamental, reusable design principles" and injected back into the population's "genome" (the system prompt or fine-tuning set) [12], [15]. This "hindsight and foresight" mechanism enables the system to learn from its own trajectory, significantly accelerating convergence [12].

\subsection{Immune Attenuation and Pareto Selection}
To prevent reward-hacking—a common failure where agents exploit a flawed verifier—the system employs an \textbf{epistemic immune response} [2]. By using \textbf{Non-dominated Sorting} and \textbf{Pareto Selection}, the architecture optimizes for both solution quality and "epistemic diversity," ensuring that the population does not collapse into a single, potentially hacked, reasoning path [3].

\section{Concrete System Architecture \& Wire Specifications}

The production architecture is designed for high-fidelity, reproducible execution using typed packets and canonical serialization.

\subsection{Typed Packets and RFC 8785 JSON}
All communication between the Proposer and the Host is encapsulated in \textbf{typed packets}. We utilize \textbf{RFC 8785 (JCS)} to ensure that the canonical representation of a reasoning trace is deterministic, preventing subtle bugs caused by non-deterministic key ordering or whitespace [2].

\subsection{Rust/Lean/SMT Integration}
The core verification engine is implemented in \textbf{Rust} for performance and safety, with tight integration to \textbf{Lean 4} for formal theorem proving and \textbf{Z3/SMT} for constraint solving [17], [18], [19]. The \textbf{Receipt Sheaf} serves as the wire protocol, where local receipts (verified by Lean or SMT) are fused into global guarantees through a Čech cohomology check [2].

\textbf{Example Schema (YAML-style):}
\begin{verbatim}
packet_type: "COCHAIN_PROPOSAL"
dimension: 1
data:
  precondition: "x > 0"
  step: "apply_mean_value_theorem"
  postcondition: "exists c in (a,b) s.t. f'(c) = ..."
receipt:
  verifier: "Lean4"
  certificate_hash: "sha256:..."
  obstruction_index: 0.0 # d_core = 0
\end{verbatim}

\section{Comparative Analysis with Current Paradigms}

\begin{table}[htbp]
\centering
\small
\begin{tabularx}{\textwidth}{XXXXX}
\toprule
Feature & PRM / ORM [38, 48] & MCTS [24] & Self-Refine [27] & \textbf{Discrete Algebraic Architecture} \\
\midrule
\textbf{Verification Basis} & Learned Reward Model & Outcome Simulation & Model Self-Critique & \textbf{Cohomological Obstruction} \\
\textbf{Integrity} & Statistical & Statistical & Heuristic & \textbf{Formal/Deterministic} \\
\textbf{Memory} & None & Tree-local & In-context & \textbf{Lineage DAGs (Lamarckian)} \\
\textbf{Failure Detection} & Post-hoc & Path-based & Implicit & \textbf{Zero-Coboundary Check} \\
\bottomrule
\end{tabularx}
\end{table}

Current PRMs (Process Reward Models) are susceptible to "miracle steps" where the model reaches a correct answer through flawed logic [15]. The algebraic architecture eliminates this by requiring a vanishing coboundary for every transition. Compared to MCTS, which explores a tree, our DAG-based approach allows for "workflow reuse" and more complex multi-path merging [8], [24].

\section{Empirical Evaluation Plan}

\subsection{Benchmarks and Stress-Tests}
The system will be evaluated on high-difficulty formal reasoning tasks:
\begin{itemize}
\item \textbf{Formal Mathematics}: miniF2F, AIME, and the \textbf{FATE} (Frontier Algebra) benchmark [16], [22], [25].
\item \textbf{Software Synthesis}: SWE-bench and \textbf{DafnyBench} for formal software verification [26].
\item \textbf{Quantitative Metrics}: We will measure \textbf{Best@B} (toxicity/error-free search outcomes), \textbf{Cycle-Consistency Energies}, and \textbf{Spectral Gaps} of the reasoning complex [1], [3].
\end{itemize}

\subsection{Diversity and Novelty}
Using Speciated Quality-Diversity (QD) metrics, we will quantify the "behavioral spread" of the generated reasoning paths, ensuring that the system explores a broad frontier of the quality-novelty space [1], [2].

\section{Failure Modes, Computational Overhead \& Boundary Conditions}

\subsection{The Accuracy-Correction Paradox}
A significant risk is the "Accuracy-Correction Paradox," where models with higher reasoning depth sometimes become \emph{less} accurate at self-correction because they "double down" on sophisticated but flawed premises [21]. The Authority Firewall mitigates this by delegating correction to an external formal host.

\subsection{Computational Overhead}
Formal verification, particularly through theorem provers like Lean, introduces substantial latency. Pre-proved theorems and "MDG-HOL" style reduction techniques are required to prune the transition space and maintain tractable CPU/memory usage [23].

\subsection{Boundary Conditions}
\begin{itemize}
\item \textbf{Non-descent}: In cases where local sections do not glue (non-vanishing $H^1$), the system may fail to provide a global answer. This is not a "hallucination" but a declared "undecidability" in the current state [11].
\item \textbf{Learned Evaluators}: The system must explicitly distinguish between formal Lean-checked steps and "soft" LLM-judged steps to avoid treating learned evaluations as sound proofs [20].
\end{itemize}

In conclusion, the integration of discrete algebraic structures with Lamarckian immune dynamics provides a robust, verifiable pathway toward frontier LLM reasoning, ensuring that AI-generated intelligence remains grounded in formal logic and structural integrity.

\section*{References}
\begin{enumerate}[label={\arabic*}.]
\item 1. Singh, Vikash; Cassel, Darion; Weir, Nathaniel; Feng, Nick; Bayless, Sam. VERGE: Formal Refinement and Guidance Engine for Verifiable LLM Reasoning. 2026-01-27. DOI: 10.48550/arxiv.2601.20055. Available at: https://scispace.com/papers/verge-formal-refinement-and-guidance-engine-for-verifiable-7izbv9m4qxfd.
\item 2. Zhou, Jin Peng; Staats, Charles; Li, Wenda; Szegedy, Christian; Weinberger, Kilian Q.; Wu, Yuhuai. Don't Trust: Verify - Grounding LLM Quantitative Reasoning with Autoformalization. arXiv.org. 2024-03-26. DOI: 10.48550/arxiv.2403.18120. Available at: https://scispace.com/papers/don-t-trust-verify-grounding-llm-quantitative-reasoning-with-55ilycgxgd.
\item 3. Zhang, Yifan; Yang, Jingqin; Yuan, Yang; Yao, Andrew Chi-Chih. Cumulative Reasoning with Large Language Models. arXiv. 2023-08-08. Available at: https://arxiv.org/abs/2308.04371v11.
\item 4. Ganguly, Debargha; Iyengar, Srinivasan; Chaudhary, Vipin; Kalyanaraman, Shivkumar. Proof of Thought : Neurosymbolic Program Synthesis allows Robust and. 2024-09-25. DOI: 10.48550/arxiv.2409.17270. Available at: https://scispace.com/papers/proof-of-thought-neurosymbolic-program-synthesis-allows-4eeohlpk3un0.
\item 5. Zheng, Zhao; Yeskendir, Koishekenov,; XianJun, Yang; Naila, Murray,; Nicola, Cancedda. Verifying Chain-of-Thought Reasoning via Its Computational Graph. 2025-10-13. DOI: 10.48550/arxiv.2510.09312. Available at: https://scispace.com/papers/verifying-chain-of-thought-reasoning-via-its-computational-0to2v2k1at5g.
\item 6. Fang, Jiwei; Zhang, Bin; Wang, Changwei; Wan, Jin; Xu, Zhiwei. Graph of Verification: Structured Verification of LLM Reasoning with Directed Acyclic Graphs. arXiv.org. 2025-06-14. DOI: 10.48550/arxiv.2506.12509. Available at: https://scispace.com/papers/graph-of-verification-structured-verification-of-llm-g2oagembctay.
\item 7. . ProofNet++: A Neuro-Symbolic System for Formal Proof Verification with Self-Correction. 2025-06-02. DOI: 10.48550/arxiv.2505.24230. Available at: https://scispace.com/papers/proofnet-a-neuro-symbolic-system-for-formal-proof-6xmyw70dvh6z.
\item 8. Singh, Yash Raj. Graph-Memoized Reasoning: Foundations Structured Workflow Reuse in Intelligent Systems. arXiv.org. 2025-11-11. DOI: 10.48550/arxiv.2511.15715. Available at: https://scispace.com/papers/graph-memoized-reasoning-foundations-structured-workflow-mgjltwdc0olq.
\item 9. Wu, Yuhuai; Jiang, Albert Qiaochu; Li, Wenda; Rabe, Markus N.; Staats, Charles; Jamnik, Mateja; Szegedy, Christian. Autoformalization with Large Language Models. 2022-05-25. DOI: 10.48550/arXiv.2205.12615. Available at: https://scispace.com/papers/autoformalization-with-large-language-models-2oqsfpiu.
\item 10. Leang, Joshua Ong Jun; Hong, Giwon; Li, Wenda; Cohen, Shay B.. Theorem Prover as a Judge for Synthetic Data Generation. arXiv.org. 2025-02-18. DOI: 10.48550/arxiv.2502.13137. Available at: https://scispace.com/papers/theorem-prover-as-a-judge-for-synthetic-data-generation-g0a2e784pm9c.
\item 11. Vo, Thi Kim Trang; Le, Nam Tien; Vo, Thi Kim Nguyet; Tran, Minh Khang; Tran, Duy Phuong. A Verifier-Guided Explainable Reasoning Framework with Gold-Anchored QLoRA, Task-Aware Mixture-of-Experts, and Group-Relative RLVR. arXiv. 2026-09-04. Available at: https://arxiv.org/abs/2609.05221v1.
\item 12. Zhang, Q; Mao, Q; Cai, H; Zhao, K; He, Y; Lei, X. Learning to Prove, Not Just to Answer: Reinforcement Learning from Formal Verification for Natural-Language Logical Reasoning. Google Scholar. Available at: https://arxiv.org/abs/2609.37203.
\item 13. Elija, Perrier. Typed Chain-of-Thought: A Curry-Howard Framework for Verifying LLM Reasoning. 2025-10-02. DOI: 10.48550/arxiv.2510.01069. Available at: https://scispace.com/papers/typed-chain-of-thought-a-curry-howard-framework-for-h04f3qkq5ep2.
\item 14. Yoo, Haanju. FormalizerInsideLLM: A Constraint-Based Reasoning Framework for Large Language Models via Axiomatic Control. 2025-04-22. DOI: 10.21203/rs.3.rs-6413006/v1. Available at: https://scispace.com/papers/formalizerinsidellm-a-constraint-based-reasoning-framework-41eb2xma54e4.
\item 15. Dantas, PIerre; Cordeiro, L.E.; Sun, Youcheng; Junior, Waldir. The 4/δ Bound: Designing Predictable LLM-Verifier Systems for Formal Method Guarantee. arXiv.org. 2025-11-30. DOI: 10.48550/arxiv.2512.02080. Available at: https://scispace.com/papers/the-4-d-bound-designing-predictable-llm-verifier-systems-for-opbjme895pf0.
\item 16. Mihai, Boicu. Diagnosing and Repairing LLM Proof Failures: An Error Taxonomy and APOLLO-Guided Corrections on MiniF2F. 2025-10-17. DOI: 10.13021/jssr2025.5169. Available at: https://scispace.com/papers/diagnosing-and-repairing-llm-proof-failures-an-error-uxg5vk24vc1z.
\item 17. Ospanov, Azim; Farnia, Farzan; Yousefzadeh, Roozbeh. APOLLO: Automated LLM and Lean Collaboration for Advanced Formal Reasoning. arXiv.org. 2025-05-09. DOI: 10.48550/arxiv.2505.05758. Available at: https://scispace.com/papers/apollo-automated-llm-and-lean-collaboration-for-advanced-uh6ev0ni6xif.
\item 18. Ji, Xingguang; Liu, Yahui; Wang, Qi; Zhang, Jingyuan; Yue, Yang; Shi, Rui; Sun, Chenxi; Zhang, Fuzheng; Zhou, Guorui; Gai, Kun. Leanabell-Prover-V2: Verifier-integrated Reasoning for Formal Theorem Proving via Reinforcement Learning. arXiv.org. 2025-07-11. DOI: 10.48550/arxiv.2507.08649. Available at: https://scispace.com/papers/leanabell-prover-v2-verifier-integrated-reasoning-for-formal-j762u0eoia5w.
\item 19. Zhou, Yuhao; Tripakis, Stavros. Towards Language Model Guided TLA+ Proof Automation. arXiv.org. 2025-12-10. DOI: 10.48550/arxiv.2512.09758. Available at: https://scispace.com/papers/towards-language-model-guided-tla-proof-automation-9keiqazxnm4o.
\item 20. Uluşan, Zeynel A.; Akbudak, Burak S.; Erer, Can S.; Şahin, Gözde Gül. FormalRewardBench: A Benchmark for Formal Theorem Proving Reward Models. arXiv. 2026-05-11. Available at: https://arxiv.org/abs/2605.10141v1.
\item 21. Li, Yin. Decomposing LLM Self-Correction: The Accuracy-Correction Paradox and Error Depth Hypothesis. arXiv. 2025-12-24. Available at: https://arxiv.org/abs/2601.00828v1.
\item 22. Wanyi, He; Yue-feng, Wang; Guo-xiong, Gao; Yongle, Hu; Jing-ting, Wang; Peihao, Wu,; Liang, Xiao; Bin, Dong. FATE: A Formal Benchmark Series for Frontier Algebra of Multiple Difficulty Levels. 2025-11-06. DOI: 10.48550/arxiv.2511.02872. Available at: https://scispace.com/papers/fate-a-formal-benchmark-series-for-frontier-algebra-of-w1ct5fk86pou.
\item 23. Abed, Sa'ed. The Verification of MDG Algorithms in the HOL Theorem Prover. 2009-10-13. Available at: https://scispace.com/papers/the-verification-of-mdg-algorithms-in-the-hol-theorem-prover-2m94b74riw.
\item 24. Huang, Bingning; Nguyen, Tu; Zimmer, Matthieu. Tree-OPO: Off-policy Monte Carlo Tree-Guided Advantage Optimization for Multistep Reasoning. arXiv. 2025-09-11. Available at: https://arxiv.org/abs/2509.09284v3.
\item 25. Zhang, Terry Jingchen; Jiang, Wenyuan; Liu, Rongchuan; Wang, Yisong; Yang, Junran; Wang, Ning; Ni, Nicole; Huang, Yinya; Sachan, Mrinmaya. Lean Meets Theoretical Computer Science: Scalable Synthesis of Theorem Proving Challenges in Formal-Informal Pairs. arXiv.org. 2025-08-21. DOI: 10.48550/arxiv.2508.15878. Available at: https://scispace.com/papers/lean-meets-theoretical-computer-science-scalable-synthesis-wlj87mejf968.
\item 26. Loughridge, Chloe; Sun, Qinyi; Ahrenbach, Seth; Cassano, Federico; Sun, Chuyue; Sheng, Ying; Mudide, Anish; Misu, Md Rakib Hossain; Amin, Nada; Tegmark, Max. DafnyBench: A Benchmark for Formal Software Verification. 2024-06-12. DOI: 10.48550/arxiv.2406.08467. Available at: https://scispace.com/papers/dafnybench-a-benchmark-for-formal-software-verification-dx1riudiyf.
\item 27. Yao, Zonghai; Parashar, Aditya; Zhou, Huixue; Jang, Won Seok; Ouyang, Feiyun; Yang, Zhichao; Yu, Hong. MCQG-SRefine: Multiple Choice Question Generation and Evaluation with Iterative Self-Critique, Correction, and Comparison Feedback. arXiv. 2024-10-17. Available at: https://arxiv.org/abs/2410.13191v4.
\end{enumerate}
\end{document}


---

## Pass-one review and second-pass research prompt

**Status:** Research guidance; no implementation or authority effect.  
**Basis:** The first-pass outputs in this file and the companion comparative tooling note. The review identifies mathematical and architectural issues; it is not a complete source-code audit of PFP or OEPCIV.

### Selection and corrections

**Selected model for pass two: ChatGPT Pro Deep Research.** Its pass treats the six estates as proposals, separates algebraic checks from semantic verification, recognizes the task-to-formal-specification gap, and designs controls that could show the cochain layer adds no value. Its citations, current-model claims, and repository assertions still require independent source verification.

| Pass | Useful contribution | Correction or research risk |
|---|---|---|
| ChatGPT Pro Deep Research | Distinguishes the edge quotient Q¹ = C¹ / im d⁰ from H¹ = ker d¹ / im d⁰; proposes independent checkers, negative controls, and Baldwinian controls. | A research synthesis is not evidence that the current OEPCIV implementation satisfies its proposed contracts. Audit every cited source and code path. |
| GLM 5.3 | Concrete graph algorithms, receipt types, and implementation questions. | Its H¹ dimension formula ignores attached 2-cells; its one-turn-auditor proof changes the carrier after stipulating a fixed one; decay of antibody weights does not bound the number of injected tokens. Its gate sketch mints EXACT at the cochain stage before domain verification. |
| DeepSeek V4 | Useful primal/dual repair LP. | The general Hodge decomposition also has a coexact component. A nonclosed d¹c ≠ 0 defect cannot be a class in H¹. Treat timing and benchmark figures as unverified until reproduced. |
| Cerebras | Offers candidate architecture and interfaces. | For a genuine cochain complex, d²(d¹c) = 0 identically; this cannot serve as the proposed alarm. Its DAG/cycle treatment and millisecond performance assertions need revision. |
| SciSpace | Bibliography leads for formal verification. | A “receipt sheaf” and cohomological fusion of local receipts are not specified as executable checkers. Vanishing coboundary does not establish semantic truth. Verify each reference at its primary source. |

**Corrections to the original brief:** Treat the named One-Turn Auditor Insufficiency result as conditional on hidden historical information, not a general theorem against local auditing. Treat discrete Bianchi identities, holonomy, inverse-lineage PageRank, four disjoint model populations, and hop-weighted antibody inheritance as hypotheses or design options. Do not promise zero-allocation solvers, general natural-language verification, production readiness, or prompt-size bounds without a measured implementation and a stated trusted computing base.

### Highest-value investigations

1. **Small certificate pilot:** Specify and check a finite rational cochain or obstruction lemma in Lean/Mathlib. Record the theorem statement, imports, axiom census, kernel check, and receipt. Compare direct Lean plus [Pantograph](https://github.com/stanford-centaur/PyPantograph) with [LeanDojo-v2](https://github.com/lean-dojo/LeanDojo-v2) only when structured tracing or training is needed. Lean's [proof validation guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) separates a checked proof from confidence that its statement formalizes the intended problem.
2. **Incremental screening experiment:** Compare the same domain verifier with and without a typed cochain precheck. Measure independently verified task success, false rejection of valid proposals, invalid proposals filtered, latency, certificate bytes, and verifier calls at matched budgets. Remove the precheck if it adds cost or rejection without measurable benefit.
3. **Failure-memory pilot:** Use [AutoPrompt](https://github.com/Eladlev/AutoPrompt) only to propose boundary cases; compare with property-based/metamorphic generation such as [Hypothesis](https://hypothesis.readthedocs.io/). Label cases with an independent oracle. Start with exact-repeat rules, then require a covering argument before a generalized hard refusal. Compare no memory, retrieval, evaluation-only (Baldwinian) use, and inherited (Lamarckian) rules. Track false refusals and prompt bytes.
4. **Conditional tooling:** Use [vLLM structured outputs](https://docs.vllm.ai/en/stable/examples/features/structured_outputs/) only if local inference serving needs grammar-constrained generation. Grammar compliance is not mathematical validity. For SMT, investigate [cvc5 Alethe proof output](https://cvc5.github.io/docs-ci/docs-main/proofs/output_alethe.html) with an independent checker and declared theory coverage.

The comparative tooling note should replace “13 external GitHub repositories” with a checked inventory of the approximately 18 named projects/tools, pin commit versions, and distinguish inspected behavior from proposed integration. It should place grammar-constrained decoding during generation, and distinguish a hash or signature from a proof. For exact rational packets under [RFC 8785](https://www.rfc-editor.org/rfc/rfc8785.html), define a string representation and normalization rule.

### Cross-disciplinary mechanisms across OEEIS, OEPCIV, and OEWAS

**Status:** Candidate research translations from the attached cross-disciplinary report (2026-10-08), not implementation claims. A result about tissues, bacteria, reaction networks, tumors, or insects does not establish an LLM safety theorem. The papers below motivate specific tests; the software contract and its evidence must be established independently. The named paths for morphogenetic fields, CRISPR arrays, checkpoint blockade, pathway decomposition, and idiotypic networks in the report are **proposed seams**, not verified live modules.

The existing ownership boundaries matter: [OEEIS](../../009_oeeis/README.md) owns antibody eligibility, separate admission, activation, and false-positive oversight; [OEPCIV](../../../../pciv/documentation/README.md) owns immutable genomes, occurrences, lineage, and candidate selection; [OEWAS](../../011_oeadversary/09_panel_v0_1_oewas_ingress.md) owns typed instruction-plan compilation and its distinct human-approved admission. The OEWAS typed-ingress document says canonical cutover is still false. An OEEIS admitted guard cannot admit an OEWAS plan; a fitness score cannot activate a guard or admit a genome.

| Natural analogy and software hypothesis | OEEIS role | OEPCIV role | OEWAS role | Test and boundary |
|---|---|---|---|---|
| CRISPR spacers / adaptive memory: retain a precise known-failure fingerprint | Extract a **candidate** exact-match pattern only from a host-validated failure receipt; require scope, checker version, polarity controls, expiry, and independent admission before activation. | Link the typed failure to immutable parent/child genomes and compare inheritance with retrieval-only and no-memory controls. | Query only the admitted active snapshot at a bound pre-dispatch/pre-seal gate; preserve the original candidate and matching receipt. | Measure repeated verified failures, valid-subject false matches, bytes, and lookup/inference cost. A hash is an identity hint, not a semantic proof; “zero overhead” is unsupported. Compare with [IMAG](https://arxiv.org/abs/2512.03356) as prior art, not as validation of this design. |
| Bioorthogonality / self-tolerance: a guard should spare valid work | Reuse the existing thymus/self-panel and Treg/false-positive receipts before proposing a rule revision or suspension. | Include false-refusal rate and verified task success in selection; keep clean math, code, and instruction cases held out across generations. | Reject a proposed anti-skill whose interface/effect scope widens an admitted plan; keep a guard finding distinct from plan admission. | Predeclare benign and malicious panels; test must-match and must-not-match controls. “Zero cross-reactivity” and an arbitrary 1,000-case panel are goals, not established properties. |
| Social-insect compartmentalization: isolate untrusted work from live state | Separate mined candidates, externally admitted specifications, and active guard snapshots. | Keep mutation, task execution, evaluation, and population promotion as separate custodial actions with distinct receipts. | Keep source operands, compiled plan, signed admission decision, and live Adversary ingress separate; refuse missing or stale bindings. | Inject a poisoned candidate record or unadmitted instruction and show no live dispatch or promotion. The [typed-ingress contract](../../011_oeadversary/09_panel_v0_1_oewas_ingress.md) already specifies much of this separation. |
| CRN composability / pathway decomposition: independence from timing | Diagnose mismatched evidence and subject bindings, without treating a chemical theorem as a software proof. | Replay a fixed genome/occurrence assignment across scheduler orders, separating stochastic proposal bytes from deterministic verification. | Compare typed input/output colours, effect bounds, source digests, and compiled substitution traces for the same plan under varied worker delays. | Require identical canonical *verification decisions* for identical frozen inputs, not identical LLM generations. Vary interleavings, retries, and missing ports; compare with [Chalk et al.](https://arxiv.org/abs/1907.00053) only as a compositional analogy. |
| Idiotypic regulation / second-order guard oversight | Use existing Treg false-positive oversight to propose anergy or revised scope; a detector may not silence itself or another detector only by disagreement. | Audit whether an inherited guard suppresses a valid lineage; retain a held-out counterexample and reactivation test. | Consume the externally active guard state through the immune port; do not create a second autonomous suppression authority in an operad. | Test an overbroad guard on benign code/proofs and verify a separate review decision is needed to change live activation. |
| Bioelectric potential / morphogenetic shape | Candidate diagnostic over a **declared, typed** state invariant (e.g., obligation count or resource balance); no authority from embedding drift. | Explore whether a measurable state descriptor predicts failure beyond simpler counters. | Optionally screen a typed workflow graph for declared invariants, with the domain checker still deciding correctness. | Defer until a formal state map, invariant, and cheap baseline exist. [Manicka and Levin](https://arxiv.org/abs/1912.04246) and [MacLennan and McBride](https://arxiv.org/abs/1908.08787) do not prove that dialogue has a target manifold. |
| Checkpoint evasion and mimicry: untrusted text impersonates higher authority | Bind detector finding and independent host danger observation to the exact subject; inspect origin/role and evidence rather than model-authored “danger.” | Add fitness-gaming and prompt-injection canaries to held-out evaluation; canary failure triggers review, not an automatic truth verdict. | Preserve trust labels and original bytes when routing untrusted content. Do not “strip polite padding” or role-play framing before verification: that transformation could remove task semantics or hide evidence. | Test forged system headers, benign quotations, and attacker text with identical surface motifs. Structural fingerprints remain candidate retrieval signals until externally checked. |
| Synthetic lethality / two-hit interaction | Study conjunctions only where an explicit policy already requires two independent signals; preserve any single hard-failure gate. | Treat pairs of diagnostics as search/triage features; no automatic fitness or admission credit. | Never allow a hard-failed transition only because a second diagnostic is zero. | Compare two-signal activation with the current OEEIS contract; do not reinterpret Phi1/Gamma2 as a blanket permission rule. |

**First cross-system pilot:** exact-repeat failure memory plus a pinned benign panel. Freeze a task, OEWAS plan digest, OEEIS active registry/profile, OEPCIV genome and occurrence, checker identity, and resource ledger. Generate typed failures using independent oracles; compare no memory, candidate retrieval, and externally admitted exact-match guards. Measure assigned-task verified success, valid refusals, false refusals, repeat-failure incidence, match time, and context bytes. Run a poisoned-memory fixture and a changed-checker-version fixture. No inherited or mined record may mutate a current authoritative task, instruction plan, or active guard registry.

**Second pilot:** timed, concurrent OEWAS handoffs with frozen input bytes and the same admitted guard snapshot. Vary model latency and worker order, then replay the canonical verification body and joined attestations. A mismatch should produce a typed residual or UNKNOWN; a model's stochastic output must be frozen by digest for a meaningful replay comparison. Retain the current [OEWAS consolidation status](../../008_oeop/atlas/23_plan_oewas_consolidation_oeeis_and_demo_integration.md) as a cutover boundary.

**Deferred research:** graph-Laplacian “semantic drift,” automatic checkpoint unblinding, global mimicry alarms, and autonomous anti-anti-skill suppression. None earns authority from a biological analogy. Each needs a typed measurement, a simpler baseline, an independent ground truth, and an explicit false-positive cost before a runtime seam is proposed.

### Prompt for ChatGPT Pro Deep Research — pass two

Conduct an adversarial second research pass on my Proposal Fidelity Protocol (PFP), Engine Epistemic Immune System (OEEIS), Prompt Civilization (OEPCIV), and Workflows, Agents & Skills (OEWAS). I will supply this pass-one compilation, the cross-disciplinary OEEIS report, the comparative tooling note, and, where available, the current OEPCIV V1.0RC plan and source files. Treat all of them as proposed specifications and candidate evidence. If a referenced source is unavailable, mark its implementation status **UNINSPECTED**. Do not infer that the code implements the prose.

Your goal is to determine which narrow components are mathematically sound, independently checkable, and worth a first implementation experiment. Investigate the following:

**A. Certificate boundary and formal-math pilot.** Design the smallest useful finite rational cochain or obstruction lemma in Lean 4. Provide the exact theorem statement, what its kernel-checked proof establishes, required imports and axioms, the informal-to-formal specification gap, and a replayable receipt. Compare direct Lean + Mathlib, Pantograph, and LeanDojo-v2; recommend the larger stack only if tracing or training provides a measured benefit. Separate tactic/proof search, independent checking, signed provenance, and human or policy authorization. Inspect primary documentation and repository code at pinned versions and identify exact interface paths.

**B. Cochain screening versus ordinary verification.** Define one typed representation in which C⁰, C¹, C², d⁰, d¹, admissible transformations, and the domain verifier all have explicit meanings. Keep Q¹ = C¹ / im d⁰ distinct from H¹ = ker d¹ / im d⁰. Supply one worked defect correctly caught by the screen, one valid case at risk of rejection, and one invalid semantic claim the screen misses. Explain why d²d¹ = 0 alone cannot certify reasoning quality. Compare domain verification alone against cochain screening followed by the same verifier on matched tasks and compute. State a quantitative stop condition for removing the cochain screen.

**C. Verified failure memory.** Compare AutoPrompt-style synthetic boundary search, property-based or metamorphic generation, and a simple random baseline against an independent deterministic oracle. Specify the typed failure receipt, an exact-repeat antibody, a proposed generalized antibody, a checkable covering obligation for hard refusal, and a scheduling-only alternative. Test false refusals, task transfer, poisoned memory, stale rules, context bytes, and verified task success. Compare no memory, episodic retrieval, Baldwinian evaluation-only use, and Lamarckian inheritance. A weight of 2⁻ᵈ is not a token budget: define actual byte/token caps, deduplication, expiry, and eviction.

**D. OEPCIV integration, if the plan and code are supplied.** Check conditional obligations when a valid refusal terminates a task; allowed-task success denominators; separation of immutable hashed payloads from mutable receipt/attestation views; atomic assignment and reservation lifecycles; claim-kind-to-checker binding; and a total shared rule for multi-parent domain applicability. Label each finding as a specification gap, demonstrated code defect, or already resolved, with file/section evidence. A signed evaluation receipt alone must not imply population admission.

**E. Cross-system biological analogies, as falsifiable software hypotheses.** Read the supplied cross-disciplinary OEEIS report, the integration map in this document, and their primary papers. Audit each analogy's exact computational claim and classify it as existing mechanism, useful proposed test, unsupported extrapolation, or duplicate of a simpler design. Prioritize scoped exact-repeat memory, false-positive tolerance, trust compartmentalization, and timing-independent typed workflow replay. Map candidate receipt -> OEEIS independent admission/activation -> OEWAS separately admitted plan and bounded execution -> OEPCIV occurrence/evaluation and future lineage, preserving each distinct authority boundary. Design one poisoning/false-refusal test and one concurrency/replay test. Do not infer that a graph potential detects semantic drift, that hashes prove semantic equivalence, that removing conversational framing is safe, or that two weak diagnostics can waive a single hard failure. Identify which named modules in the attached report actually exist before suggesting a patch.

Use primary sources: official documentation, standards, repositories at pinned commits, and original research papers. Audit striking numerical results and named theorems in pass one instead of repeating them. For every consequential claim, provide a direct URL or source path, the exact supporting passage or interface, and what remains your inference. Include negative results and simpler prior art that might make a proposed layer unnecessary. A zero cochain residual certifies only the declared encoded invariant unless domain semantics are independently bound.

Deliver in this order:

1. A one-page decision memo ranking A–C by information gained per week of work.
2. A claim audit table: supported, conditional, incorrect, or unverified, with corrections.
3. Formal definitions, proofs or counterexamples for claims on which implementation depends.
4. A repository table: reuse, inspect, or defer, with the exact component and integration cost.
5. Three small experiments with fixtures, independent ground truth, controls, denominators, matched budgets, success thresholds, and stop conditions. Report authorization errors separately from verified task success and valid refusal.
6. A minimal receipt and authorization lifecycle showing which bytes are hashed, what is signed, what the checker validates, and which distinct action authorizes admission. Include UNKNOWN, valid refusal, and failure during retries.
7. Prioritized, section-specific changes to the OEPCIV plan, if supplied.
8. A three-estate OEEIS/OEPCIV/OEWAS mechanism map with existing versus proposed seams, duplicate mechanisms, two falsifying pilots, and precise conditions for deferring the remaining biological analogies.

Prefer bounded conclusions and decisive tests over another broad manifesto. Do not claim implementation, performance, novelty, or publication-grade verification without inspected evidence.

<!-- source: thymus_screening_note.md -->

# Thymus screening soundness: Lemma C and the OEEIS self-panel gate in core Lean

**AuthorityEffect:** None. Proposal only; the status upgrade is Jeremy's.

Source revision read: `dbccpage/the_symbol_game` `origin/main` at
`8ac5da188390a93252614dfbb707f15d2c4fba42` (merge of #1152, 2026-10-17). The
prompt was written against `9ac0cd73d`; the cited lines of `paper.md` moved by
two (A.4 opens at line 727, the limitation paragraph is lines 750 to 752, the
test name is at line 754). The ledger row P3-22 is still line 37.

## Statement

Over a universe `U`, a detector rule has a screened predicate `P : U → Bool`
and an executed predicate `E : U → Bool`. A panel is a `List U`. The screen
*admits* the rule for `S` when every member of `S` has `P x = false`
(`admits`, `ThymusScreening.lean:36`). The rule *fires* on `S` when some
member has `E x = true` (`fires`, line 40). Screening is *sound* for `S` when
admission excludes firing (`soundFor`, line 43), and *never rejects a
harmless rule* for `S` when not firing implies admission
(`neverRejectsHarmless`, line 50).

**Lemma C** (paper A.4, lines 727 to 760; ledger P3-22):

1. `(∀ S, soundFor P E S) ↔ (∀ x, E x = true → P x = true)` — `sound_all_iff`.
2. `(∀ S, neverRejectsHarmless P E S) ↔ (∀ x, P x = true → E x = true)` —
   `never_rejects_all_iff`.
3. Both together `↔ (∀ x, E x = P x)` — `both_all_iff`.

**Self-Panel Soundness** (OEEIS note Section 2.2, lines 80 to 97). With
`thymusAdmit d sealed := sealed.all (fun s => !d s)` and
`falsePositives d sealed := (sealed.filter d).length`:
`thymusAdmit d sealed = true → falsePositives d sealed = 0`
(`self_panel_soundness`). The source writes the mean
`(1/|S|) Σ d(s) = 0`; the numerator is what is mechanized, and the mean is
zero for every nonempty panel. `thymus_admit_iff` shows the Bool gate is
`admits d sealed`, and `self_panel_sound_for_every_panel` is Lemma C part 1
at `E = P = d`.

## Proof

Part 1, forward: fix `x` with `E x = true`; case on `P x`. If `P x = false`,
the singleton panel `[x]` admits the rule (its only member is `x`,
`eq_of_mem_singleton`), so soundness for `[x]` forbids firing, yet
`⟨x, x ∈ [x], E x = true⟩` is a firing. Backward: an admitted rule has
`P x = false` on every member; a firing member would give `P x = true`, and
`false = true` is refuted by `Bool.false_ne_true`. Part 2 is the same with
`E` and `P` exchanged: if `E x = false`, the rule is harmless for `[x]`, so
it is admitted, so `P x = false`, against `P x = true`. Part 3 combines the
two by a four-way Bool case split. The Thymus part is an induction on the
sealed list: `all` splits as `&&` (`band_eq_true_iff`, by `decide`), `!d a =
true` is `d a = false` (`bnot_eq_true_iff`), and an admitted detector
filters nothing (`filter_eq_nil_of_admits`, by `rw [List.filter, ha]`).

Negative control (paper lines 754 to 760): universe `Record` with two self
records; `screenedByName` is constantly `false` (no record names
`MISSING_WITNESS`), `executedNoWitness` is `true` on the record without a
`"witness"` field. `control_admitted` and `control_fires_count = 1` are by
`decide`; `control_not_sound` and `control_implication_fails` are terms.

## What was reused and what Lemma C does not say

Reused: only core Lean 4 (`List.Mem`, `List.all`, `List.filter`, `Bool`); no
imports, no `Classical`, no library lemma beyond the definitions' equations.
Every cited theorem prints an empty axiom set.

The paper's own limit, quoted from lines 750 to 752: "Even $E=P$ guarantees
only the stated panel-relative property. It does not show that the panel
contains every valid input, nor estimate a false-suppression rate outside
it." The Lean says the same: every statement quantifies over members of a
given finite panel. Nothing here speaks to panel coverage or to behaviour
off the panel.

"Not yet attempted" re-checked at `8ac5da188`: `lean_theorems: []` at
`math_epistemic_immune_system_and_negative_selection.md:28` (now edited);
`004_oepfp/lean4/` held `CarrierOrigin.lean` and a README; `015_pfp/003`
has no `lean4/`; the WDP monograph has zero hits for "thymus", "self
panel", "negative selection", "screened predicate"; the obligations
register had no row (SG-EIS-001 appended, `status: OPEN` because
`PROPOSED_LEAN` is not in the file's status vocabulary; the `lean:` field
carries `PROPOSED_LEAN`).

## Proposed wording for P3-22 (deposit not edited)

Evidence column, append: "mechanized in
`education/documentation/004_oepfp/lean4/ThymusScreening.lean`
(`sound_all_iff`, `never_rejects_all_iff`, `both_all_iff`; Lean 4.34.0, no
axioms) at commit <merge commit>". The deposit carries `SHA256SUMS`, so this
is Jeremy's edit and repin.

## Receipt

- Exact command: `lean ThymusScreening.lean` run in
  `education/documentation/004_oepfp/lean4/`
- Tool version: `Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit
  293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)`, release tarball
  `lean-4.34.0-linux.tar.zst` from GitHub (the elan installer host returned
  403 through the container proxy)
- Exit status: 0
- Tested scope: the one file, 264 lines; output:

```
'Oeeis.Thymus.sound_all_iff' does not depend on any axioms
'Oeeis.Thymus.never_rejects_all_iff' does not depend on any axioms
'Oeeis.Thymus.both_all_iff' does not depend on any axioms
'Oeeis.Thymus.thymus_admit_iff' does not depend on any axioms
'Oeeis.Thymus.self_panel_soundness' does not depend on any axioms
'Oeeis.Thymus.self_panel_sound_for_every_panel' does not depend on any axioms
'Oeeis.Thymus.control_not_sound' does not depend on any axioms
```

Jeremy's check on Windows: `cd education\documentation\004_oepfp\lean4`
then `lean ThymusScreening.lean` with `leanprover/lean4:v4.34.0`.

## Compaction envelope

- **Supports:** Lemma C parts 1 to 3 and Self-Panel Soundness as stated
  above, for every type `U`, every Bool predicate pair and every list panel,
  with no axioms.
- **Does not support:** anything about panel coverage, false suppression
  outside the panel, the mean FPR as a rational, or the runtime thymus code
  (P3-25 is a source audit, not formalized here).
- **Narrowest defensible claim:** a core-Lean file elaborates with exit 0 on
  Lean 4.34.0 and prints an empty axiom set for the seven cited theorems.
- **Next test:** `lean education/documentation/004_oepfp/lean4/ThymusScreening.lean`
  on Jeremy's machine.
- **Changeset:** branch `claude/thymus-screening-soundness-lean-8yai2f` from
  `8ac5da188`; files: `004_oepfp/lean4/ThymusScreening.lean` (new),
  `004_oepfp/docs/thymus_screening_note.md` (new),
  `004_oepfp/math/math_epistemic_immune_system_and_negative_selection.md`
  (list value), `004_oepfp/math/07_mathematical_obligations_register.yaml`
  (one row appended).
