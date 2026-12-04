# Primary sources

**AuthorityEffect:** None.

The design and analysis are kept here. The four preserved transcript and
prompt files are in the Genesis archive. Their bytes are recorded in the
[archive checksum manifest](../../../atlas/archive/000_genesis/003_u1_genesis/SHA256SUMS).

| File | Original name | What it contains |
| --- | --- | --- |
| [design_derivation_v0.md](design_derivation_v0.md) | `omega_engine_derivation_v0.md` | The experimental design, written before any trial: principles, hidden comparison targets, pre-registered branches, controls. |
| [analysis_derivation_v1.md](analysis_derivation_v1.md) | `omega_engine_derivation_v1.md` | Analysis of Trial 1 (lines 1 to 583) and of Trial 2 up to Result 16 (lines 585 to 1190). Written in the second person to the author; who wrote it is not recorded. |
| [trial_1_transcript.txt](../../../atlas/archive/000_genesis/003_u1_genesis/docs/sources/pre_genesis/sources/trial_1_transcript.txt) | `oe_prompt_and_response_deepseek_v0.0.md` | Recorded Trial 1 prompts and responses. |
| [trial_2_transcript.txt](../../../atlas/archive/000_genesis/003_u1_genesis/docs/sources/pre_genesis/sources/trial_2_transcript.txt) | `oe_prompt_and_response_deepseek_v1.0.md` | Recorded Trial 2 prompts and responses. |
| [full_replay_prompt_pack.txt](../../../atlas/archive/000_genesis/003_u1_genesis/docs/sources/pre_genesis/sources/full_replay_prompt_pack.txt) | `oe_prompt_and_response_deepseek_v1.1.md` | Input packet supplied for the full-history replay. |
| [full_replay_transcript.txt](../../../atlas/archive/000_genesis/003_u1_genesis/docs/sources/pre_genesis/sources/full_replay_transcript.txt) | `oe_full_generator_results_v1.md` | Recorded full-history replay responses. |

What the record does not contain:

- the model identifier, sampling settings or dates. The files are called
  "DeepSeek v0.0, v1.0, v1.1", but those are file versions, not model versions;
  the design asked for the model metadata to be recorded (`design_derivation_v0.md`
  line 414) and it was not;
- any count of trials beyond these three runs, or any pass rate;
- any host check of a reply. Every judgement of "admissible", "correct" or
  "lawful" in the analysis files is a human or advisor-model judgement.
