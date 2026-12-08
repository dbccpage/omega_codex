# Current source map: 004 Proposal Fidelity Protocol

AuthorityEffect: None.
Review date: 2026-11-16.
This page is a map of source on disk. It is not a proof, not a learner outcome, and not a test result.

## Read this first

- The live Python package is `omega_engine_pfp/`. There is no top-level `pfp/` directory in this checkout.
- Start with one task, one explicit contract, and one independent check. The hub still says the protocol is work in progress.
- Two-signal screening lives in `omega_engine_pfp/workflows/families/immunity.py`. This map does not restate that function as a theorem.
- Caller feedback lives in `omega_engine_pfp/workflows/families/caller_feedback.py`. The 2026-11-16 PFP review says the default store still looks for `eis/antibodies/pharmacy_catalog.json`, which is not on disk. The catalog that is on disk is `omega_engine_epistemic_immune_system/antibodies/pharmacy_catalog.json`.
- The same review says `NativeImmuneFenceRenderer` still reads a v1 `error` field on a v2 refusal envelope. That is a defect report, not a fix, and `immunity.decide` was not changed.
- Spoken files exist for a few curriculum scenes. They are not a finished course, and there is no video file in this strand.

## Code

- `omega_engine_pfp/domain/` holds aggregates, bounded contexts, entities, ports, and value objects, plus modules such as `cochain.py`, `evaluator.py`, and `packet_codec.py`.
- `omega_engine_pfp/use_cases/`, `infrastructure/`, `controllers/`, and `entrypoints/` are present.
- `omega_engine_pfp/workflows/` holds numbered workflow folders and `workflows/families/` (`immunity.py`, `caller_feedback.py`, `fidelity.py`, `civilization.py`, and layer modules).
- `omega_engine_pfp/documentation/` is package prose. It is not the education strand.
- Older education routes that say `pfp/`, `workflows/`, `operads/`, or `adversary/` do not resolve at the repository root.

## Tests

- `omega_engine_pfp/tests/` is present. This map does not say the suite passed.
- `omega_engine_pfp/workflows/families/tests/` is present. Same limit.

## Prose

- Hub: `omega_engine_education/documentation/004_oepfp/README.md` and `index.md`.
- Large neighbors: `_how_to_play/`, `curriculum/`, `encyclopedia/`, `levels/`, `math/`, `grammar/`, `docs/`, `rewriting/`.
- `docs/16_current_types_and_learnings.md` and `docs/17_runtime_ownership_and_replay.md` are older source notes. Their declared paths predate this package name.
- Audio on disk: five MP3 files and one WAV under `004_oepfp/curriculum/media/voiceovers/`.
- Captions on disk: `004_oepfp/curriculum/scenes/narration/scene2_captions.srt` and `scene2_captions.vtt`.
- Scene 2's own notes treat one MP3 as stale. This map did not play the files and did not check captions against speech.

## What this does not show

- It does not show that a notebook run is a learner outcome.
- It does not show a video file. A storyboard is text.
- It does not show that a pilot count from October 2026 still matches this tree.
- It does not show that fidelity was established for every task.
- It does not show a fresh pytest run.
