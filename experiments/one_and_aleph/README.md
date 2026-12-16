# ONE AND ALEPH model rounds

Custody of the live model runs of `C:\Users\a343o\Downloads\fugu.md` up to the line before `Instructions to Grok`. Brief sha256 `9c624679ccf661d62a6c042fa470582598b5ecee1e0cc7128ee91c9a1d79325f`.

AuthorityEffect: none. A status string in a model ledger is that model's label. These files are not a host proof.

Prompts and responses are stored as written. `runner.pid` and `__pycache__` are omitted. No API key is in these files.

## max-deepseek

Complete 50-round pairing of `fugu-max-v1.0` and `deepseek/deepseek-v4-flash-0731`.

- Started `2026-12-15T20:04:51Z`. Ended `2026-12-16T00:42:55Z`. `state.json` status `done`, `completed_rounds` 50.
- 100 prompts, 100 response markdown files, 100 `.ok.json` sidecars, and 50 ledger append markers.
- Round 2 Deepseek first returned empty content (`finish=error`, 332700 completion tokens). That failure is `responses/r02-deepseek_deepseek-v4-flash-0731.FAILED.txt` and `.attempt1.FAILED.txt`. The same model was called again at 384000 completion tokens with `--reasoning-effort low`. That retry is the saved round-2 response.
- Independent finals: `finals/fugu-max-v1.0.md` and `finals/deepseek_deepseek-v4-flash-0731.md`.
- Ledger: `ledger/accumulated.md`. Trace: `trace/narrative.md`.

## fugu-max-ultra

Stopped pairing of `fugu-max-v1.0` and `fugu-ultra-v2.0`. This directory was not resumed.

- Round 1 of both models and round 2 of Fugu Max are saved, with `.ok.json` sidecars.
- `responses/r02-fugu-ultra-v2.0.md` is the incomplete body from the interrupted retry. It has no `.ok.json`.
- `responses/r02-fugu-ultra-v2.0.attempt1.FAILED.txt` records `IncompleteRead`.
- `state.json` still says `status` `running` and `completed_rounds` 1 because the process was stopped before the runner rewrote the status.
- `runner.py` is the scheduler used for both directories.

## What was not stored as a successful answer

- No Ultra round-2 completion.
- No substitute model was called in place of a failed seat.
- Host execution of model checkers is not copied here. Round-1 Python checks were run outside this tree. Later Lean sketches were not executed by the host.
