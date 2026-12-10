# Woland design v004–v100

**AuthorityEffect:** None
**authorized_by:** null

**Terms.** These are drafts for review. This file sits outside the three trees named by the compressed-documentation ledger, so that ledger is unchanged. v004 through v010 keep the single capability already written in `experiments/anomalon/omega_engine_moscow/woland_v0001/roadmap_v002_v010.md`. This file does not rebuild those versions and does not assign their capability to a second version. v011 through v042 each add one catalog binding taken from anomalon commit `9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e`, tree `omega_engine_pfp/`. The yaml is cited, not copied. v043 through v100 have no capability until a later census names one unbound file in that tree. A version whose demo cannot be stated as a failing test does not start. `authority_effect` stays `None`. `authorized_by` stays null. This file is not a receipt and not a V1.0RC.

The mine that prompted this draft is `anomalon/omega_engine/woland_versions/runs/NEXT-W-1/MINE.md`. v001 through v003 do not load a prompt template. v001 rejects the key `prompt_template_id`. v002 and v003 have no `mine-operads` command and no `screen` command.

## Lists that stay separate

The v001 stage list is `INTAKE`, `PROPOSE`, `CHECK`, `CRITIQUE`, `INTEGRATE`, `MINE`, `SEAL`. The PFP public pipeline is eleven other stages, controller `pfp-staged.0.3`, files `stage_1_admit.yaml` through `stage_11_evidence_plan.yaml`. The four lists already kept apart in `experiments/anomalon/omega_engine_moscow/woland_v0001/documentation/06_opponent_open.md` stay apart. The eleven-stage pipeline is a further list. `RQ-WOL-04` stays OPEN. No version in this file merges those schedulers.

The live call set named for v008 remains Construct, Discriminate, Check, Critique, and Integrate. PFP stage seats `seat_begemot`, `seat_koroviev`, `seat_woland`, `seat_margarita`, and `seat_the_master` are inactive labels on the stage row that cites them. A binding version records the label and does not dispatch it.

The eight-letter tape stays the v003 alphabet. A PFP stage name, a mode id, and a template slug are not tape letters.

## v004–v010

Each row's capability, demo, and falsifier stay in `experiments/anomalon/omega_engine_moscow/woland_v0001/roadmap_v002_v010.md`. The neighbor is a catalog file a later reader may open. The neighbor is not the capability, and this draft does not import it.

| Version | Capability that stays | Catalog neighbor, not imported |
| --- | --- | --- |
| v004 | Two-signal quarantine. Signal 2 alone does not select a lockdown. Status stays `CANDIDATE`. | `modes/mode_04_epistemic_antibody_injections/contract.yaml` |
| v005 | One genome id, no self-edge, retrieved precedent at causal weight zero. | `prompts/templates/template_p_star_family.yaml` and `template_p_subprompt_family.yaml` |
| v006 | One `import Init` Lean snippet and its exit code. | `modes/mode_09_lean4_proof_kernel_elaboration/contract.yaml` |
| v007 | Local Symbol Game shell: a typed refusal or a replay id. No path dependency on `symbol_host_runtime`. | `modes/modes_manifest.yaml` |
| v008 | Active seats stay the five v001 names. Other names stay inactive. | PFP stage seats listed above |
| v009 | Moves discharge, build, enlarge, refuse. `authorized_by` stays null. | `modes/mode_14_fail_closed_typed_refusal/contract.yaml` |
| v010 | Adjacent identical idempotent labels collapse. Distinct labels keep order. | `modes/mode_05_skill_injection_and_operad_morphisms/contract.yaml` |

`OBS-11` and `CHAL-12` stay OPEN on v004. `DX1` stays OPEN. `OBS-04` stays OPEN. `NEXT-W-1` stays OPEN.

## v011 prompt template gate

**New capability.** A mine body carries `prompt_template_id`. The id is one of the twelve `templates/` slugs, or the finite-QM profile id `omega.pfp.finite-qm.prompt-template.v2`. Any other string, and a missing id, is refused before an operad id is made.

Slugs read from `omega_engine_pfp/infrastructure/yaml/prompts/templates/` on that anomalon commit: `operad_compressed`, `operad_categorical`, `p_star_family`, `p_subprompt_family`, `pfp_r0001`, `pfp_t0001`, `pfp_t0002`, `pfp_t0003`, `role_registry`, `single_slot`, `standard_base`, `typed_contract`. The finite-QM header is `prompts/finite_qm/prompt_template.yaml`. The operad catalog json stays out of the system prompt, as that directory's README says. This version does not send the template to a model.

**Demo.** A fixture whose id is `operad_compressed` passes the gate and may then be mined by the v001 rules. A fixture with no id fails before an id exists.

**Falsifier.** A test that mines the recorded NEXT-W-1 traces with no `prompt_template_id`, or with a slug outside that list, and still emits an operad id, must fail.

The recorded NEXT-W-1 traces do not receive a template id in this draft. The finite-QM profile was not the prompt those rows used.

## v012–v022 one PFP stage each

**New capability.** The version records one stage file name, the requires list below, and the executor kind. It does not run the pipeline. It does not rename the stage into a v001 stage. The seat string is an inactive label.

| Version | File | Requires | Executor | Inactive seat label |
| --- | --- | --- | --- | --- |
| v012 | `stage_1_admit.yaml` | none | host | none |
| v013 | `stage_2_ideation.yaml` | 1 | model | `seat_begemot` |
| v014 | `stage_3_audit.yaml` | 1, 2 | model | `seat_koroviev` |
| v015 | `stage_4_l2_extraction.yaml` | 2, 3 | model | `seat_begemot` |
| v016 | `stage_5_evaluation.yaml` | 2, 4 | host | `seat_woland` |
| v017 | `stage_6_adversarial.yaml` | 2, 4, 5 | model | `seat_margarita` |
| v018 | `stage_7_challenge_replay.yaml` | 4, 5, 6 | host | none |
| v019 | `stage_8_selection.yaml` | 5, 7 | host | `seat_the_master` |
| v020 | `stage_9_receipt.yaml` | 1, 5, 7 | host | none |
| v021 | `stage_10_hand_off.yaml` | 9 | host | none |
| v022 | `stage_11_evidence_plan.yaml` | 9 | model | none |

Source of the requires table: `omega_engine_pfp/infrastructure/yaml/stages/README.md` on the cited commit. A later build reads the stage yaml and checks that the README row still matches. A mismatch is a refusal, not a silent edit.

**Demo.** The version prints its one file name and its requires list, with `authorized_by` null.

**Falsifier.** A test that accepts the PFP name as a v001 stage token, or that dispatches the inactive seat, must fail.

## v023–v042 one mode each

**New capability.** The version records one mode file path from `modes/modes_manifest.yaml`. It does not execute the mode, does not open a socket, and does not treat the mode title as a mathematical result. Mode 18's catalog title mentions a moduli variety. Binding that file does not close `NEXT-W-1`.

| Version | Manifest id | File |
| --- | --- | --- |
| v023 | 1 | `mode_01_hieroglyphics_and_glyph_alphabets/contract.yaml` |
| v024 | 2 | `mode_02_packets_and_sealed_envelopes/contract.yaml` |
| v025 | 3 | `mode_03_attention_head_and_logit_steering/contract.yaml` |
| v026 | 4 | `mode_04_epistemic_antibody_injections/contract.yaml` |
| v027 | 5 | `mode_05_skill_injection_and_operad_morphisms/contract.yaml` |
| v028 | 6 | `mode_06_cot_scratchpad_boundary_probes/contract.yaml` |
| v029 | 7 | `mode_07_sn_permutation_and_braid_equivariance/contract.yaml` |
| v030 | 8 | `mode_08_discrete_cochain_involutions/contract.yaml` |
| v031 | 9 | `mode_09_lean4_proof_kernel_elaboration/contract.yaml` |
| v032 | 10 | `mode_10_cemetery_dag_mining/contract.yaml` |
| v033 | 11 | `mode_11_woland_adversarial_tribunal/contract.yaml` |
| v034 | 12 | `mode_12_simplicial_triangulation_and_regge/contract.yaml` |
| v035 | 13 | `mode_13_normal_form_confluent_chase/contract.yaml` |
| v036 | 14 | `mode_14_fail_closed_typed_refusal/contract.yaml` |
| v037 | 15 | `mode_15_interactive_tui_repl_board/contract.yaml` |
| v038 | 16 | `mode_16_4e_cognitive_autopoiesis/contract.yaml` |
| v039 | 17 | `mode_17_polygraph_confluence_consensus/contract.yaml` |
| v040 | 18 | `mode_18_mub6_moduli_variety/contract.yaml` |
| v041 | 19 | `mode_19_genesis_first_cut_arb/contract.yaml` |
| v042 | 20 | `mode_20_multi_agent_debate_oversight/contract.yaml` |

**Demo.** The version prints its manifest id and file path, with `authority_effect` `None`.

**Falsifier.** A test that runs the mode contract, or that changes `NEXT-W-1` because mode 18 was named, must fail.

## v043–v100

No capability is assigned. Each number is reserved for one unbound file under `omega_engine_pfp/` named by a later census of a named anomalon commit. The census skips files already bound in v011 through v042. A version in this range does not start without that file name. This draft does not invent the file, the demo, or the falsifier.

Directories seen at the yaml root, and not scheduled above, include `contracts`, `cycle_balance`, `demo_runners`, `fixtures`, `gates`, `judge_audit`, `rewriting`, `schemas`, `taxonomy`, and `wires`, plus `pfp_data_types.yaml`. They are eligible for a later census. They are not assigned here. The rest of `omega_engine_pfp/` outside `infrastructure/yaml/` is also unassigned. Package roots seen and not scheduled: `controllers`, `convergence`, `documentation`, `domain`, `entrypoints`, `experiments`, `fixtures`, `infrastructure`, `packet_schemas`, `regimes`, `scripts`, `tests`, `type_register`, `use_cases`, `workflows`.

## Claim boundary

Supports: a schedule that leaves v004–v010 on their signed capabilities, names one prompt-template gate, names eleven stage files, and names twenty mode files, each as one future version.

Does not support: that any version from v004 onward is built, that a PFP stage or mode has been executed, that the recorded NEXT-W-1 traces used a template, or that a catalog title is a mathematical result.

Narrowest defensible claim: v001–v003 mine without a prompt template, and the next designs cite the anomalon PFP tree one file at a time without merging its stages or seats into the v001 lists.

Next test: review this draft against `experiments/anomalon/omega_engine_moscow/woland_v0001/roadmap_v002_v010.md` before v004 is built. v004's failing test is still the one in that file.
