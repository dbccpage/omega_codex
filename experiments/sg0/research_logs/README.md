# DeepSeek research transcripts (direct, one-off calls)

These are single, non-retried DeepSeek (deepseek/deepseek-v4.1-flash-1214, via
OpenRouter) requests made directly by the operator outside the sg0 harness's
own transport (`run.py`'s `OpenRouter` class, which deliberately raises
`LIVE_TRANSPORT_UNAVAILABLE`). They are research records, not engine output,
and establish no new verification status for the harness itself.

Each round has its prompt, its visible response, and the raw JSON reply
(including token usage, provider, and finish reason).

| Round | Prompt | Response | Cost | Finish | Notes |
| --- | --- | --- | --- | --- | --- |
| SG-META-001 | sg_meta_001_prompt.txt | sg_meta_001_response.md | $0.0038 | stop | 32k cap, medium reasoning |
| SG-META-002 (1st try) | sg_meta_002_prompt.txt | (empty) | $0.00049 | length | 4,096 cap, low reasoning; all output spent on hidden reasoning |
| SG-META-002 (rerun) | sg_meta_002_prompt.txt | sg_meta_002_response.md | $0.0026 | stop | 32k cap, medium reasoning; Python checker verified locally, passes |
| RW-001 | rw_001_prompt.txt | rw_001_response.md | $0.0014 | stop | 131,072 cap, medium reasoning; Python certificate verified locally |

Total spend across all calls: roughly $0.008.

An autonomous 30-step Regge Walk was requested and started but stopped
before any call, at the operator's own instruction (token budget), so no
further rounds exist beyond RW-001.

No repository code, Lean sources, or verification rules were changed by
any of these calls. Claims in the responses are unverified mathematics
from a single model pass, not host-verified receipts.

## Regge Walk (regge_walk/)

A 30-call walk was run with
egge_walk/run_walk.py. It stopped after 7 calls (RW-007 hit the 32k token cap on hidden reasoning, no retries), total about USD 0.048. See
egge_walk/REPORT.md. The earlier statement that the walk stopped before any call is superseded.
