# Anthropic claim-hygiene continuation

The operator requested direct Anthropic API access using the existing `.env`
credential after OpenRouter refused the first pilot request for insufficient
credits. The refused attempt remains in the aggregate accounting.

Anthropic's Models API returned 404 for the previously allowlisted
`claude-sonnet-4-20250514`. The available pinned snapshot
`claude-haiku-4-5-20251001` was added to the allowlist and both registry
representations. Its weights and parameter count remain undisclosed; this does
not admit it into the separate open-weight model lane.

The v3 request retains the exact v2 bank: 50 cases, in batches of two, with one
direct and two composed calls per batch. The model stays fixed for all 75 planned
generation attempts. There are no fallback models or automatic retries. Sources,
prompts, raw responses, native run receipts, usage, latency, validation failures,
and reservations are retained. The requested output ceiling remains 100,000;
the pilot deliberately uses a lower effective cap of 4,096 tokens per request.

## Budget contract

The transport targets only the direct `https://api.anthropic.com/v1/messages`
endpoint. It pins the model, disables thinking, chooses `standard_only` service,
and supplies text without tools, media, cache controls, beta headers, or other
optional billable features. Before each dispatch it checks the authenticated
model metadata for the pinned identity, active status, 200,000-token input bound,
and 64,000-token model output bound.

The [published model tariff](https://platform.claude.com/docs/en/models/haiku-4-5/overview),
verified on October 23, 2026, is $1/M input tokens and $5/M output tokens. The
transport reserves **220,480 micro-USD per call**: the entire 200,000-token input
window plus 4,096 possible output tokens. Prompt token estimates cannot authorize
spending. The tariff pin expires at 00:00 UTC on October 24 and requires renewed
verification before later live runs. Historical offline replay uses the recorded
tariff and does not require new inference.

This is a local maximum-liability bound under Anthropic's published standard
tariff and token contract; Anthropic is not being asked to enforce a dollar cap.
Vendor usage outside the bound is refused, with raw bytes and the reservation
retained. Model token usage times the pinned tariff is reported as
`USAGE_PRICED_NOT_INVOICE_SETTLED`. It is not represented as an invoice receipt,
and reservations are not released on that calculation alone.

The prior OpenRouter attempt reserves 160,768 micro-USD. The continuation verifies
that report's digest before dispatch and accepts at most 119 further attempts
and 24,839,232 micro-USD. Seventy-five successful Anthropic attempts reserve
$16.536000; together with the prior hold, the maximum retained debit is
**$16.696768**, below the original $25 cap. A ledger refusal stops subsequent
calls; unresolved outcomes keep their full reservation.

## Invocation and evidence

```powershell
oeop --workspace . compare-workflow --request omega_engine_operads/receipts/typed_planning_v3/live-request.json --output-directory omega_engine_operads/receipts/typed_planning_v3/live --env-file C:/Users/a343o/source/repos/the_symbol_game/.env
```

The existing `replay_comparison_v2` reader also accepts v3 reports. It validates
provider identity, retained model responses, the prior receipt, aggregate budget,
tariff-based observations, and native per-case execution without another API
call. Exact recorded source and native binary bytes are required.

All evidence remains `Unadmitted`, with `AuthorityEffect: None`. Agreement is
measured separately from precision/recall against independent expected findings.
The native build limitation from the earlier delivery remains unchanged; no Rust
source is modified by this provider continuation.

## Observed result

The fixed attempt schedule finished: **50 cases, 75 Anthropic calls**, or
**76 cumulative attempts** including the earlier OpenRouter refusal. Every
Anthropic response began with a Markdown code fence. The strict JSON parser
rejected all 75; no post-hoc extraction, retries, or scoring-rule changes were
used. The report correctly remains `INCOMPLETE` for paired semantic evaluation:
**0 valid pairs**, 50 unscored cases per route, and precision/recall unavailable.
Zero false-negative counts in an unscored route must not be read as perfect
recall. Invalid scanner results prevented every dependent native execution step.

The provider reported 34,042 input and 12,224 output tokens. At the pinned tariff,
these correspond to **$0.095162**, labeled usage-priced rather than invoice
settled. The conservative aggregate ledger debit remains **$16.696768**, including
all pending reservations. The attempt and monetary ceilings were both respected.
Mean call latency was 2.179 seconds; the maximum was 4.819 seconds.

This is a negative result for strict output-format compliance under this prompt,
model, and batch protocol. It does not establish finding accuracy. A new
structured-output experiment would be a separately authorized protocol/run and
must not overwrite or relabel these responses.

The affected regression passed **147 tests**, followed by **5 focused replay
checks** covering valid and malformed responses. Offline replay of the actual
50-case schedule verifies its raw bytes, validation failures, native refusals,
source/model bindings, and budget accounting without contacting a provider.

- [Pilot summary](../receipts/typed_planning_v3/pilot-summary.json)
- [Full live report](../receipts/typed_planning_v3/live/report.json)
- [Offline replay](../receipts/typed_planning_v3/live/replay.json)
- [Source and validation manifest](../receipts/typed_planning_v3/manifest.json)
- [Evidence hashes](../receipts/typed_planning_v3/SHA256SUMS.json)

The execution revision is `0afbbd4ff74a1c02d569b2aac156afa4a8660714`; the
verification revision is `e878c81f1621fbe4385f855acd86cc9f4b208bd4`. Exact source
bytes are retained in `source_snapshot.zip`. The initial OpenRouter refusal and
the earlier passing deterministic comparison remain separate historical evidence.

The operator later authorized a [structured JSON rerun](claim_hygiene_json_rerun.md)
within the original cumulative ceilings. This failed run's raw responses, source
snapshot, reservations, and report remain byte-for-byte preserved.
