# Claim-hygiene pilot v2

The operator authorized 50 cases, at most 120 attempts, $25, and at most 100,000
output tokens per call. Two cases share each request, as explicitly selected by
the operator: 25 direct requests plus 25 prose and 25 code requests, 75 total.
This is a batched experiment; results must not be represented as the original
one-case-per-request protocol. Cases retain independent identities, expected
findings, native execution receipts, and scores. No automatic retries or fallback
are permitted. Invalid outputs and partially completed batches remain evidence.

The frozen bank contains 13 clean, 13 prose, 12 code, and 12 mixed cases. It
retains the original 20 and adds 30 with explicitly authored expectations. The
deterministic scanner is a check against those expectations, not their generator.
Findings remain lexical warnings and replacements remain unapplied suggestions.
Candidates remain `Unadmitted`, with `AuthorityEffect: None`.

## Enforced spending bound

The narrow supported deployment is the existing allowlisted
`openai/gpt-4o-mini`, routed only to `openai` through OpenRouter. Its published
maximum completion length is 16,384, so the effective run cap is 16,384, below
the operator's 100,000-token ceiling. The requested and effective limits are both
retained. This adapter does not claim support for arbitrary models or providers.

Before every dispatch the adapter checks the provider's endpoint metadata,
rejecting increased context/output limits, missing required parameter support,
unrecognized nonzero fees, or prices above its ceilings. It sends server-enforced
`provider.max_price` ceilings of $1/M prompt tokens and $2/M completion tokens,
with zero per-request/image fees, `only=["openai"]`, and fallback disabled.
The request is text only, with no tools, plugins, or message transforms.

Woland durably reserves the full 128,000-token context plus the effective output
cap at those maximum prices: **160,768 micro-USD per call**, even though these
fixtures use much less. Thus 75 calls reserve at most $12.057600; 120 calls at
these settings reserve at most $19.292160. The existing atomic budget controller
also rejects any reservation exceeding the run's declared $25 ceiling. Its
heuristic prompt estimate remains informational and cannot authorize spending.

This bound relies on the provider enforcing its token and routing-price
contracts, whose metadata and exact request body are retained per attempt.
Unknown outcomes keep their entire reservation. Provider generation receipts
settle actual billed costs by generation/attempt identity through Woland's
existing reconciler. Missing settlement stays explicit; unused reserved money
is not called a billed charge. Shared API keys and account settings are unchanged.

Provider contract references:

- [OpenRouter price-cap routing](https://openrouter.ai/docs/guides/routing/provider-selection#max-price)
- [GPT-4o-mini endpoint metadata](https://openrouter.ai/api/v1/models/openai/gpt-4o-mini/endpoints)

## Run and replay

Use a fresh directory for each invocation. Existing v1 requests/readers and
20-case evidence remain intact. A v2 request is:

```json
{"schema_version":"oeop.workflow-comparison-request.v2","run_id":"claim-hygiene-v2","profile":"live","model":"openai/gpt-4o-mini","max_cases":50,"max_calls":120,"max_cost_microusd":25000000,"max_output_tokens":100000,"batch_size":2}
```

```powershell
oeop --workspace . compare-workflow --request live-request.json --output-directory pilot-v2
```

`replay_comparison_v2(directory, repo_root=..., expected_receipt_digest=...)` in
`omega_engine_woland.infrastructure.workflow_comparison_replay_v2` repeats native
execution from the frozen responses without calling a model. It checks source,
fixture, response, batch, model, budget, execution, and scoring custody against
the caller's report digest. Exact recorded implementation and native binary
bytes are required. Replay does not assert that a model would answer identically
on a new inference.

The native host's SHA-256 is recorded in each case. The earlier fresh Rust build
limitation in [the v1 delivery](typed_workflow_planning.md) remains: no fresh host
build or repository-wide test success is inferred from this Python integration.

## Retained validation and execution

Implementation revision: `dfd7fd11b0ca2a06881b0dbe6ad092cf47d637af`.

| Check | Result |
| --- | --- |
| Focused Python regression | 148 passed; final request-digest replay checks also passed (2 tests). |
| Deterministic comparison | 50/50 pairs agree; both routes match all 59 expected findings, with zero false positives or false negatives. |
| Deterministic offline replay | 50 cases replayed through the native path without provider calls. |
| Live pilot | `INCOMPLETE`: the first request was refused with `PROVIDER_HTTP_402`; zero completed model pairs. |
| Provider funding check | Account balance was negative, while the key's weekly allowance remained positive. This is an external funding blocker. |
| Conservative live accounting | One attempted request; 160,768 micro-USD retained as an unresolved reservation, not asserted to be billed cost. |

The [evidence manifest](../receipts/typed_planning_v2/manifest.json),
[deterministic report](../receipts/typed_planning_v2/deterministic/report.json),
[replay receipt](../receipts/typed_planning_v2/deterministic/replay.json), and
[live refusal](../receipts/typed_planning_v2/live/report.json) retain the actual
results. [SHA256SUMS.json](../receipts/typed_planning_v2/SHA256SUMS.json) binds
the files, including exact implementation bytes in `source_snapshot.zip`.

At this stage, completion of the live experiment awaited provider credits.
A subsequent authorized continuation must account for this attempt:
at most **119 further attempts and 24,839,232 micro-USD**, with the same frozen
fixtures/model and no automatic retries. The refused attempt must remain in the
aggregate pilot accounting. There are no live agreement or precision/recall
results to claim from this attempt.

The operator subsequently selected the direct Anthropic API. The
[Anthropic continuation](claim_hygiene_anthropic_pilot.md) completed all 75
scheduled calls and retained a negative output-format compliance result. This
OpenRouter attempt remains unchanged in the cumulative budget accounting.
