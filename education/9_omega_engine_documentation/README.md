# Omega Engine documentation

AuthorityEffect: None. Navigation refreshed on 2026-11-02.

Start with the [2026-11-16 state of documentation](029_state_of_documentaion.md).
The [2026-11-02 state report](028_state_of_documentaion.md) remains the earlier census.
It counted a smaller tree and omitted strands this page already linked.
For code findings, use the [2026-11-16 review contents](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_product_planning_office/architecture_review/00_review_toc_and_grade.md).
The [2026-11-02 architecture index](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_ppo/architecture_review/19_review_toc_and_grade.md) is the prior guide. It does not state the 2026-11-16 grade.

## Choose the task you want to understand

| Your question | Start here | What this strand covers |
| --- | --- | --- |
| How is a prompt checked against an independent residual? | [Proposal fidelity](004_oepfp/README.md) | Proposal Fidelity Protocol and the Symbol Game. Moved from `proposal_fidelity_protocol_pfp/education/004_oepfp`. |
| How can every local check pass while the global check fails? | [Local green, global red](007_oelggr/README.md) | Local Green, Global Red. Moved from `lggr/education`. |
| How are operads and multi-agent plans specified? | [Operads](008_oeop/README.md) | Engine operads. Moved from `proposal_fidelity_protocol_pfp/education/008_oeop`. |
| How does admission separate a proposal from a decision? | [Epistemic immune system](009_oeeis/README.md) | Epistemic immune system and threat elimination. Moved from `proposal_fidelity_protocol_pfp/education/009_oeeis`. |
| How does a prompt civilization record inheritance? | [Prompt civilization](010_oepciv/README.md) | Prompt civilization and Lamarckian evolution. Moved from `proposal_fidelity_protocol_pfp/education/010_oepciv`. |
| How is a task divided, executed, checked, and recorded? | [Woland](011_oewoland/README.md) | Retinue roles, bounded execution, provider mediation, and evidence. Some pages are dated specifications; inspect their status before treating them as current implementation. |
| How does an investigation preserve observations and distinguish proposals from decisions? | [Cognitive operations](012_oecogops/README.md) | Bureaus, observations, memory, and defensive evaluation. Metaphors explain roles; they do not establish human cognitive equivalence. |
| What does a contract or governance check actually establish? | [Governance](013_oegov/README.md) | Councils, contracts, deliberation, and explicit authority limits. |
| How are requests routed and artifacts retained? | [Operating system](018_oeos/README.md) | Host requests, execution capabilities, storage, and refusal boundaries. |
| How do I run and interpret engineering checks? | [Operations](019_oeops/README.md) | Domain models, CLI flows, packaging, claims, and verification. |

## Read, predict, execute, explain

Start with one concrete example and state what you expect. Read the associated
concept page, run only an explicitly identified example in its documented
environment, then explain one successful case and one refusal. A notebook that
runs establishes that example's observed behavior; it does not establish that
a person learned it or that a general theorem is true.

Media on 2026-11-16: five MP3 files, one WAV, one SRT, and one VTT, all under
`004_oepfp`. There is no video file in this documentation directory. Thirty-one
`videos/` directories are placeholders. A storyboard is text. Scene 2 already
marks one MP3 as stale. Do not treat the audio files as a finished course.
The [2026-11-16 state report](029_state_of_documentaion.md) says what a spoken
script and a storyboard still have to earn before they count as available media.

## Relocated material

`004_oepfp`, `008_oeop`, `009_oeeis`, and `010_oepciv` live in this directory.
They were moved from `proposal_fidelity_protocol_pfp/education`. `007_oelggr`
was moved from `lggr/education`. The old
`the_symbol_game` checkout remains absent. A historical link is not an
instruction to recreate any other deleted folder. Where a successor is
not verified, record it as unresolved and keep the original source identity.
The current curriculum manifest at
[`../curriculum_manifest.yaml`](curriculum_manifest.yaml) records external
source ownership, but it does not by itself validate remote lesson bytes.

The detailed state report contains the proposed sequence for repairing broken
routes, implementing substantive notebooks, and producing accessible media.
