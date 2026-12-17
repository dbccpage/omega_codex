# Fugu — TOE v0.0

This is a research dispatch and validation seed, not a completed theory of everything or a set of model-certified proofs. AuthorityEffect: None.

The [host-authored ten-round record](rounds.md) separates the exact Python replay, candidate Lean modules and open physical interpretations. It contains no external model receipts.

From the repository root:

```powershell
python experiments/fugu/run_fugu.py --dry-run
python experiments/fugu/run_fugu.py --resume
python experiments/fugu/run_fugu.py 1 --model fugu-ultra-v2.0
python experiments/fugu/run_fugu.py 2 --model fugu-max-v1.0
```

The runner uses the repository `.env` (`FUGU_BASE_URL`, `FUGU_API_KEY`), the supplied research transcript in `prompt.md`, the terse round targets in `prompts.txt`, and corresponding actual sources under `fm/lean/Aleph`. Install `openai` and `python-dotenv` to use the preferred streaming SDK; if missing, the runner uses its standard-library SSE implementation. No credentials belong in this directory or in Git. Use `--repo` or `OMEGA_CODEX_ROOT` if executing from a separate directory.

Rounds alternate Fugu Ultra v2 and Fugu Max; the configured cap defaults to 131,072 requested output tokens per round. Override it with `--max-output-tokens`, `FUGU_MAX_OUTPUT_TOKENS`, `FUGU_ULTRA_MAX_OUTPUT_TOKENS`, or `FUGU_MAX_MAX_OUTPUT_TOKENS`. The selected cap is a request, not a verified provider limit. Raw proposals and receipts go into ignored `candidates/`; these are not executed or certified automatically. Review the source and replay with the pinned toolchain before integrating any candidate.

The source is a reconstructed text packet from the supplied research transcript, not a byte-identical export. The seed `TOEV0Seed.lean` explicitly prices local presentations and distinguishes obstruction from physical interpretation. It contains seven theorem statements. Actual scratch replay used Lean 4.35.0, rebuilding five existing Aleph source dependencies: all seven theorems checked; axiom audit found only `propext` and `Quot.sound` where used, no `sorry` or `Classical.choice`. Pinned Lean 4.33.0 was unavailable in that environment; the pinned-toolchain check remains open.

The initial ten-round dry run succeeded. No model candidate was returned: both real initial requests encountered a transport/DNS error. The local atlas packet command also failed because its Python environment lacked `dotenv`. No Fugu or pinned Lean validation is claimed.
