# Restart the Apeiron–Aleph expedition

From this folder, use Python 3.10+ with the repository checkout. The offline commands need no API key.

```sh
python restart.py
python test_restart.py
python restart.py --preview 1
```

The preview omits prior results. The live prompt includes the last two complete research records, the latest ascent and a summary of each earlier ascent. The 100 original assignments use pinned excerpts from APEIRON_ALEPH_source_cards.json. Read those as historical terms. Their digests identify transmitted segments and do not establish that the Lean compiles.

## Jeremy's first checkpoint

Set OPENROUTER_API_KEY in the environment. The following example authorizes up to USD 0.10 total and USD 0.04 per request. Adjust the limits before running. Nano quotes against advertised endpoint limits using a conservative byte bound. It can reduce completion capacity or refuse a request. These prompts are substantially larger than the historical baseline.

```sh
python restart.py --live --through 3 --budget 0.10 --per-call 0.04
```

The default model is deepseek/deepseek-v4.1-flash-1214 with high effort and up to 32000 completion tokens. See --help for overrides. Inspect restart_expedition/TR-001 through TR-003. Look for three genuinely different proposals, a separating case under unchanged terms, and a worked substitution under a binder. Check whether the model moved a primitive into the host. A parsed answer or a successful finite check alone cannot establish minimality.

Resume with a higher --through value. The budget is cumulative across restart.jsonl. Keep the same model, token ceiling, sources and script. The original nano_walk1.jsonl and bundle are separate. Preserve failed receipts. The runner halts on incomplete records, missing sources, or two consecutive ascent checkpoints with identical deltas or both reporting STALLED. A blocked run requires review. To start an independent branch, preserve the ledger and export together in a separate directory before starting a fresh budget.

All findings remain proposals. No automatic catalog promotion or Lean compilation occurs. Semantic novelty and the relevance of a submitted check still require review.
