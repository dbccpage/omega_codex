# Restart the Apeiron–Aleph expedition

From this folder, use Python 3.10+ with the repository checkout. The offline commands need no API key.

```sh
python restart.py
python test_restart.py
python restart.py --preview 1
```

The preview reconstructs earlier records from restart.jsonl and warns when history is incomplete. The live prompt includes the last two complete research records, the latest ascent and a summary of each earlier ascent. The 100 original assignments use pinned excerpts from APEIRON_ALEPH_source_cards.json. Read those as historical terms. Their digests identify transmitted segments and do not establish that the Lean compiles.

## Jeremy's first checkpoint

Set OPENROUTER_API_KEY in the environment. The following example authorizes up to USD 0.10 total and USD 0.04 per request. Adjust the limits before running. Nano quotes against advertised endpoint limits using a conservative byte bound. It can reduce completion capacity or refuse a request. These prompts are substantially larger than the historical baseline.

```sh
python restart.py --live --through 3 --budget 0.10 --per-call 0.04
```

The default model is deepseek/deepseek-v4.1-flash-1214 with high effort and up to 32000 completion tokens. See --help for overrides. Inspect restart_expedition/TR-001 through TR-003. Look for three genuinely different proposals, a separating case under unchanged terms, and a worked substitution under a binder. Check whether the model moved a primitive into the host. A parsed answer or a successful finite check alone cannot establish minimality.

Resume with a higher --through value. The budget is cumulative across restart.jsonl. Keep the same model, token ceiling, sources and script. The original nano_walk1.jsonl and bundle are separate. Preserve failed receipts. The runner halts on incomplete records, missing sources, or two consecutive ascent checkpoints with identical deltas or both reporting STALLED. A blocked run requires review. To start an independent branch, preserve the ledger and export together in a separate directory before starting a fresh budget.

All findings remain proposals. No automatic catalog promotion or Lean compilation occurs. Semantic novelty and the relevance of a submitted check still require review.

## Verify cumulative prompts

Run `python test_restart.py` offline. The fixture creates an operad at AA-001 and an antibody at AA-002, repeats the operad at AA-003, then resumes after AA-004. The test captures the OpenRouter HTTP body with networking mocked. AA-005 must contain both complete candidates even after AA-002 leaves the recent records. The fixture tests transmission only.

After the first three live steps, inspect `python restart.py --preview 4` or the exported prompt.txt for a completed step. The user JSON contains candidate_memory.operads and candidate_memory.antibodies. Each key identifies exact candidate content. Origins include step and SHA-256 of the canonical JSON pair [system, prompt]. The uses array records decisions about prior IDs. No candidates are imported from the earlier 25 calls.

All candidates remain unverified. Exact repeats share one entry with multiple origins. Revisions get separate IDs. The full collection is sent each time, so check prompt size and cost before a long run. The runner cannot guarantee relevant use or mathematical correctness. A ledger from an earlier version of restart.py has a different campaign digest.
