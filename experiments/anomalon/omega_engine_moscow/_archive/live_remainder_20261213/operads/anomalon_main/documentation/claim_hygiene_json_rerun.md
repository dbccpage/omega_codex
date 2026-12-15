# Structured JSON claim-hygiene rerun

The operator authorized correcting the JSON failure and rerunning all 50 frozen
cases within the original 120 attempts and $25. The v2 OpenRouter refusal and v3
Anthropic output-format failures remain immutable evidence.

## Protocol correction

The v4 request uses the same allowlisted `claude-haiku-4-5-20251001` snapshot and
lexical checks. The prompt now consistently requests an object keyed by case ID;
the earlier appended instruction to return an array is removed. Each request
uses Anthropic's `output_config.format` JSON schema through the existing Woland
request builder. Every supplied case ID and finding field is required, with no
additional properties. The schema contains only public case IDs and field types;
expected findings remain host-only. Host validation still checks field presence,
primitive types, positive lines, path ownership, and strict JSON. Refusals and
truncated responses retain their bytes and stop execution without retries.

See the [official structured-output contract](https://platform.claude.com/docs/en/build-with-claude/structured-outputs).
Its additional system prompt is billed as input tokens, covered by the existing
full-context reservation. Tools, fallback, automatic retries, thinking, and paid
prompt caching remain disabled. Suggestions remain unapplied; all evidence is
`Unadmitted` with `AuthorityEffect: None`.

Five cases per batch require 10 direct, 10 prose, and 10 code calls. Each case
still runs deterministic native merging, suggestions, and reporting. This is a
new protocol version: no failed response is repaired or rescored after the fact.

## Cumulative limits

The exact v3 receipt is pinned, its v2 ancestor revalidated, and its cumulative
76 attempts / 16,696,768 micro-USD debit retained. The v4 contract cannot exceed
the remaining 44 attempts / 8,303,232 micro-USD. This run further restricts itself
to **30 attempts / 6,614,400 micro-USD**. At 220,480 micro-USD per dispatch, the
complete schedule reaches **106 cumulative attempts / $23.311168 reserved**.
The actual output cap is 4,096 tokens per call, below the authorized 100,000.
The [pinned model tariff](https://platform.claude.com/docs/en/models/haiku-4-5/overview)
was rechecked on October 23; the existing tariff pin expires October 24 at 00:00
UTC. No model-usage estimate releases retained budget reservations.

## Reproduction

```powershell
oeop --workspace . compare-workflow --request omega_engine_operads/receipts/typed_planning_v4/live-request.json --output-directory omega_engine_operads/receipts/typed_planning_v4/live --env-file C:/Users/a343o/source/repos/the_symbol_game/.env
```

The output directory must not already exist. The version-aware offline reader
verifies source/model/schema bindings, raw responses, per-case native execution,
scores, and cumulative budget without generating new responses. Historical v3
replay uses its preserved source snapshot or commit, rather than current drivers.

No Rust code changes in this continuation. The earlier fresh native build
limitation remains; each native run records the binary hash actually used.

## Validation before live execution

140 affected regression tests passed, followed by 17 final v4 tests, including
50-case native simulation/replay, schema substitution, required fields, partial
batches, truncation/refusal, cumulative budgets, and preservation of failed bytes.
Test isolation, explicit staging, and domain inward dependencies passed. The
broader clean-architecture checker found four pre-existing violations in
`omega_engine_operations/use_cases/cicd/gate_resolution.py`,
`use_cases/release/rc_gate_receipt.py`, and
`use_cases/verification/system_red_team/{attack_cases,run_attacks}.py`.
Those files are unchanged. No repository-wide clean-check claim is made.

## Observed rerun

All **50 cases** were submitted in **30 calls**. All 30 responses passed strict
JSON and field validation: no fences, malformed JSON, retries, fallback, or
post-hoc extraction. The attempt schedule completed. The paired semantic report
remains `INCOMPLETE`: **43 comparable pairs, 27 agreements (62.79%)**.

Seven cases failed the existing finding-identity normalization during scoring:
`prose-6`, `prose-7`, `code-6`, `code-7`, `code-11`, `mixed-7`, and `mixed-12`.
Six used capitalized lexical terms; `mixed-12` included `fundamental` instead of
`fundamentally`. The evaluator stops scoring a case at its first normalization
error, which also leaves some later route scores absent. These failures are
retained, without case folding, inferred identities, or score fill-in.

| Route | Scored cases | True positive | False positive | False negative | Precision | Recall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 47/50 | 16 | 1 | 39 | 94.12% | 29.09% |
| Composed | 43/50 | 39 | 2 | 9 | 95.12% | 81.25% |

Precision and recall apply only to the scored cases in that route, with different
coverage. Unscored cases do not establish correctness. Agreement is neither
accuracy nor admission, and 50 synthetic fixtures remain a bounded pilot.

The rerun used 52,163 input and 4,232 output tokens, corresponding to **$0.073323**
at the pinned tariff. Both Anthropic runs together total **$0.168485 usage-priced**,
not invoice-settled. Reservations remain held: **$23.311168 / $25** cumulatively,
including the OpenRouter refusal. Cumulative attempts are **106 / 120**.

The execution commit is `83743dfa7`; the replay verification commit is
`89f780a43`. Seven additional focused replay checks passed, including valid JSON
whose finding identity cannot be scored. The replay extension preserves the
recorded failures and scores; it changes no inference or execution behavior.

- [Pilot summary](../receipts/typed_planning_v4/pilot-summary.json)
- [Full live report](../receipts/typed_planning_v4/live/report.json)
- [Offline replay](../receipts/typed_planning_v4/live/replay.json)
- [Source and validation manifest](../receipts/typed_planning_v4/manifest.json)
- [Evidence hashes](../receipts/typed_planning_v4/SHA256SUMS.json)
- [Preserved failed Anthropic run](../receipts/typed_planning_v3/live/report.json)


The subsequent [retained-response completion](claim_hygiene_retained_completion.md)
resolves the seven scoring failures under a new, pinned scoring policy. It scores
both routes for all 50 cases using no new provider calls, retains this historical
result unchanged, and records 29/50 agreements within the same cumulative budget.
