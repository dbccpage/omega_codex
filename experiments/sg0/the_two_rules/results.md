# Live run results

**Model** `deepseek/deepseek-v4.1-flash-1214` through OpenRouter. Nano requested 393,216 completion tokens per call. OpenRouter reported a 1,048,576 token context and 393,216 max completion tokens at run time.

**Run** One dispatch for each of the 20 planned steps, with the planned basin rotation. All 20 calls settled and the JSONL ledger replayed. OpenRouter reported 19,110 input tokens, 166,689 output tokens, and $0.0325416054 total cost.

| Result | Count | Detail |
|---|---:|---|
| Answered | 12 | Proposal parsed and attached host check recorded as checked or refused. |
| Malformed | 8 | Seven replies supplied a list of claim kinds where one kind was required. The final reply was an incomplete 22 character object. |
| Dispatch attempts | 20 | No automatic retries. Malformed responses remain recorded outcomes. |

The host check status `checked` means only that the submitted payload ran through the named finite checker. It does not verify the model's accompanying prose. `refused` means the submitted payload did not meet checker requirements. The full request, response, usage, check result, and hash-linked ledger are in [live-ledger.jsonl](live-ledger.jsonl). A concise step replay is in [live-replay.jsonl](live-replay.jsonl). The command's JSON line output is in [live-run.jsonl](live-run.jsonl).
