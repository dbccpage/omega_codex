# State of documentation

Review date: 2026-11-16. AuthorityEffect: None.
The filename keeps the spelling `documentaion`.
This page replaces the 2026-11-02 census as the current reading guide. The older page remains [028_state_of_documentaion.md](028_state_of_documentaion.md). Its counts listed five strands and about 164 files. The entry README of that same day already linked ten strands.

Two documentation reviews and one education-tree review were read before this page was written:

- `omega_engine_product_planning_office/architecture_review/12_education_and_claim_hygiene.md`
- `omega_engine_product_planning_office/architecture_review/13_documentation_prose_upgrades.md`
- `omega_engine_product_planning_office/architecture_review/14_documentation_media_and_remaining_strands.md`

Code grades live in [00_review_toc_and_grade.md](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_product_planning_office/architecture_review/00_review_toc_and_grade.md). The engine grade there is **C+**. The grades below are about the documentation, not about that code.

## Grades

| Question | Grade | Why |
| --- | --- | --- |
| Prose a newcomer can follow | C- | Several hubs now point at a 2026-11-16 source map. The mass of the tree is still `004_oepfp` (1089 files) with October routes to `pfp/`, `workflows/`, and `adversary/`. |
| Laboratory completeness | D | 238 notebooks are in the tree. Thirteen contain `return True`. Twenty-four contain `assert True`. Strand 019 advertises notebooks and has none. |
| Recording-script readiness | D+ | Track 1000 in strand 007 can be read aloud. Other storyboards are text plans. Some say a check was tested without naming a command that was run. |
| Delivered audio, captions, and video | D | Five MP3 files, one WAV, one SRT, and one VTT exist, all under strand 004. Scene 2 marks one MP3 as stale. There is no video file. This review did not play the audio and did not check the captions against speech. |

## What is on disk

A fresh walk reported **1528** files under `omega_engine_education/documentation`, **1015** Markdown files, and **238** notebooks.

| Strand | Files | Markdown | Notebooks | Media note |
| --- | ---: | ---: | ---: | --- |
| 004_oepfp | 1089 | 723 | 200 | 5 MP3, 1 WAV, 2 caption files, 0 video |
| 007_oelggr | 29 | 21 | 2 | `videos/` placeholders |
| 008_oeop | 88 | 57 | 2 | figures, 0 recordings |
| 009_oeeis | 76 | 49 | 13 | 0 recordings |
| 010_oepciv | 80 | 47 | 11 | 0 recordings |
| 011_oewoland | 54 | 41 | 2 | one-cell notebooks |
| 012_oecogops | 32 | 22 | 4 | `ooutwire/` path is absent |
| 013_oegov | 27 | 17 | 4 | planning-office epic links were stale |
| 018_oeos | 29 | 17 | 0 | 8 JPEG diagrams, 0 notebooks |
| 019_oeops | 22 | 19 | 0 | no lesson 02 file |

Thirty-one `videos/` directories contain only a placeholder. A storyboard is not a recording. A notebook that returns true is a scaffold.

## What each strand is showing

- **004 Proposal fidelity.** How to pair a prompt contract with an independent check. The live package is `omega_engine_pfp/`. The hub's start table still uses older root names. Spoken scene files exist and are not a course.
- **007 Local green, global red.** A finite case where local checks pass and the joint check fails. The crate is `omega_engine/crates_rs/omega_local_green_global_red_lggr/`, Cargo name `omega_epk`. Track 1000 is the best short lesson in the set.
- **008 Operads.** Coloured composition for skills. The live package is `omega_engine_operads/`. The hub still speaks OEWAS and links a missing `014_normal_forms` page. Prose grade from the documentation review: D.
- **009 Epistemic immune system.** Pharmacy, thymus, and admission as code, not as biology. The live package is `omega_engine_epistemic_immune_system/`. The hub's `verified` stamp points at paths that are not in this checkout.
- **010 Prompt civilization.** Lineage, mutation, and fitness scores that do not mint authority. The live package is `omega_engine_prompt_civilization/`.
- **011 Woland.** A swarm entry and a retinue of strategy labels. There is no `omega_engine_woland/stage/` directory. Specifications `01` through `14` need their own status lines.
- **012 Cognitive operations.** Domain types for bouts, probes, and refusals. The warfare gate on disk is under `omega_engine_governance/anomalon_councils/`, not an `ooutwire/` folder in this package.
- **013 Governance.** Council and contract lessons. They do not establish that a council is in session. The epic register that exists is `omega_engine_ppo/plans/epics/oegov/`.
- **018 Operating system.** A user-space host. The useful pair is the package README plus `tests/test_oeos_host_refuses_unchecked.py`, which expects `HOST_REQUEST_REFUSED`. That test was not re-run for this page.
- **019 Operations.** Workstation checks and receipts. `skill_operad/` is not in this package. It is in `omega_engine_operads/`.

## What changed on this date

Each of the ten strands gained `00_current_source_map.md`, and each hub gained a short pointer. The governance hub no longer links the missing `omega_engine_product_planning_office/plans/epics/oegov/` tree. The operations hub no longer says `skill_operad/` lives inside operations. The entry README now records the audio files that exist and the video files that do not.

The curriculum bodies were not rewritten. A thousand lesson files in strand 004 were not edited. No audio or video was recorded.

## How to make the set detailed and easy to hear, watch, and read

Use one shape for every new lesson, in this order:

1. Five spoken sentences. Name the package path. Name one file. Name one refusal.
2. One worked example a reader can predict before they run it.
3. One counterexample or refusal, with the code or the test file named.
4. A source card: code, tests, prose. Say what was not run.
5. Stop. Do not add a second metaphor in the same sitting.

Audio stays a script until a recording file exists, a person has played it, and a caption file matches that take. Video stays a storyboard until an MP4 or WebM file exists and the same check has been done. The first pilot to record, if one is recorded, should be the operating-system host refusal: parsed JSON in, `HOST_REQUEST_REFUSED` out. The first lesson to copy in prose is strand 007 track 1000.

Do not mark a `videos/` directory as a lecture. Do not treat a seven-minute timing note from 2026-11-02 as a finished episode. That note was a pacing sketch.

## Next documentation edits, in order

1. Repair the start-here table in `004_oepfp/README.md` and `004_oepfp/index.md` so each link either resolves or says the target is absent.
2. In strand 007, point level 07 at the Rust files in `omega_epk` and mark the missing receipt link on track 1000.
3. Demote `maturity: production` and `claim_status: verified` on hubs 008, 009, 010, 012, 018, and 019 to the source-map date, unless a later page attaches a command and a retained result.
4. Label one-cell `return True` notebooks as scaffolds in the curriculum indexes.
5. In strand 019, stop calling missing notebooks and placeholder videos a lesson package. Add the missing lesson 02 only when there is a real `Result` example to run.
6. Keep `_design_docs/omega_engine_components.md` marked as a catalog with known stale links until it is regenerated. The 2026-11-02 report said most broken links sat there. This pass did not re-count them.

A folder of lessons is not evidence that a person learned the idea.
