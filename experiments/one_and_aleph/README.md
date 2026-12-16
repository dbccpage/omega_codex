# ONE and Aleph

This directory is the single experiment for ONE, Aleph, Aleph IR/NF, and the question of why the Omega Engine has two productive rules. It absorbs the former `experiments/why_only_two_rules` experiment; the old path is a navigation stub, not a second research home.

- [IR_NF_SUMMARY.md](IR_NF_SUMMARY.md) summarizes the instigating prompts, the scoped input IR, and the observational and constructive normal forms.
- [ONE_RESPONSES.md](ONE_RESPONSES.md) and [GEMINI_RESPONSES.md](GEMINI_RESPONSES.md) preserve the earlier prompt and response volumes.

- [WHY_ONLY_TWO_RULES.md](WHY_ONLY_TWO_RULES.md) preserves the conditional research note and its counterexamples.
- [RESEARCH_CONTRACT.md](RESEARCH_CONTRACT.md) joins the two lines of investigation, identifies existing mathematical and implementation owners, and defines the next finite acceptance tests.

## Model-round archive

Custody of the live model runs of `C:\Users\a343o\Downloads\fugu.md` up to the line before `Instructions to Grok`. Brief sha256 `9c624679ccf661d62a6c042fa470582598b5ecee1e0cc7128ee91c9a1d79325f`.

AuthorityEffect: none. A status string in a model ledger is that model's label. These files are not a host proof.

The campaign directories contain the retained run files. See the archive review below for the Round 1 prompt discrepancy. `runner.pid` and `__pycache__` are omitted. No API key is in these files.

## max-deepseek

Complete 50-round pairing of `fugu-max-v1.0` and `deepseek/deepseek-v4-flash-0731`.

- Started `2026-12-15T20:04:51Z`. Ended `2026-12-16T00:42:55Z`. `state.json` status `done`, `completed_rounds` 50.
- 100 prompts, 100 response markdown files, 100 `.ok.json` sidecars, and 50 ledger append markers.
- Round 2 Deepseek first returned empty content (`finish=error`, 332700 completion tokens). That failure is `responses/r02-deepseek_deepseek-v4-flash-0731.FAILED.txt` and `.attempt1.FAILED.txt`. The same model was called again at 384000 completion tokens with `--reasoning-effort low`. That retry is the saved round-2 response.
- Independent final-round replies from [Fugu Max](max-deepseek/finals/fugu-max-v1.0.md) and [DeepSeek Flash](max-deepseek/finals/deepseek_deepseek-v4-flash-0731.md).
- Ledger: `ledger/accumulated.md`. Trace: `trace/narrative.md`.

## fugu-max-ultra

Stopped pairing of `fugu-max-v1.0` and `fugu-ultra-v2.0`. This directory was not resumed.

- Round 1 of both models and round 2 of Fugu Max are saved, with `.ok.json` sidecars.
- `responses/r02-fugu-ultra-v2.0.md` is the incomplete body from the interrupted retry. It has no `.ok.json`.
- `responses/r02-fugu-ultra-v2.0.attempt1.FAILED.txt` records `IncompleteRead`.
- `state.json` still says `status` `running` and `completed_rounds` 1 because the process was stopped before the runner rewrote the status.
- [runner.py](fugu-max-ultra/runner.py) is the archived scheduler for both pairings. It references the original Windows checkout, local brief, and model caller.

## Recorded limits

- No Ultra round-2 completion.
- No substitute model was called in place of a failed seat.
- Host execution of model checkers is not copied here. Round-1 Python checks were run outside this tree. Later Lean sketches were not executed by the host.

## Archive review

- Verified all 103 completed response hashes and character counts against their sidecars. Both finals are byte-identical to their Round 50 responses. The stopped Ultra Round 2 body has no success sidecar.
- Of 103 prompts with sidecars, 99 match their recorded prompt hashes. The four Round 1 copies contain the accumulated Round 1 ledger. The [runner](fugu-max-ultra/runner.py) writes prompts before its completion check, which allows a resumed run to overwrite a completed call's prompt. Replacing the populated ledger section with the initial ledger header from `Run.prepare`, and recomputing its embedded SHA-256 markers, reproduced all four recorded prompt hashes. The campaign archive retains the stored snapshots.
- The final-round prompts withhold the other participant's Round 50 reply and incorporate earlier exchanges. The standing brief still names Max and Ultra. Use the controller's participant field and the sidecar to identify the actual responding model in the Max–DeepSeek run.
- The finals work within a chosen finite chain doctrine with phase and quotient structure. They offer candidate obstructions and explicit model comparisons within those terms. The finite count of lift classes gives no reconstruction of amplitudes, measurement, or the Born rule. The linked IR/NF synthesis addresses a different finite contract, where recoverability and construction can be tested independently.
