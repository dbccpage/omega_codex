# V6: matched Workbench formatting experiment

Freeze before paid dispatch. Keep v4/v5 capsules, reports and protocols unchanged.
This exploratory follow-up uses observed failures to design an intervention; it
is not a confirmatory study of general prompt quality. Historical replies are
not repaired or given replacement historical quality scores.

In v5, the old Workbench had 13 failures with top-level fields nested inside an
unclosed recommendation, two punctuation failures near its explanation, and
five duplicate decision-key failures. V4 shows similar structures. These are
observations, not proof of a mechanism. The intervention requests calculations
and unknowns before one final recommendation, a short explanation, each key once,
and a valid JSON Schema guide instead of an inline pseudo-JSON field list. It
also clarifies the user prompt's request for a completed result. The schema is
prompt text and exported metadata, not provider-enforced decoding or evidence
that an answer is correct. No output parser or factual acceptance rule changes.

Use 60 fresh tasks, generator seed 20261113, with text/numeric tuples disjoint
from seeds 20261108-20261112. Thirty supported controls and thirty unfamiliar
whole-USD comparisons (three phrasings) retain the v5 distribution: 24 cases
with unknown financial topics, cycling seven nonempty tax/shipping/stock masks,
and 15 no-feasible-quote cases. Supplier labels and binding are supplied; generator
truth and expected answers never enter participant prompts.

Three matched arms, each three samples per task, are randomized into one fixed
540-call schedule:

- A: the strong plain baseline built from the exact v5 binary's field guide and
  rules, with raw seed and binding.
- B: actual v5 Workbench preparation on the new seed using its retained exact
  binary (SHA-256 `8a452221d98e5fcd73ccfa6c343b722d544e9127a1e5a1da6d07dd48faa90f35`).
- C: actual revised Workbench preparation. Extraction, family selection, facts,
  unknowns and input bindings must equal B. Only the formatting prompt bundle
  and its schema metadata change. All arms retain U5 and the same task rules.

DeepSeek Flash `deepseek/deepseek-v4.1-flash` via OpenRouter; temperature 0.7,
top_p 1, reasoning disabled requested, 1600 output tokens. Identical decoding
settings in all arms; no response_format constraint, model switch, repair turn,
automatic retry or sample extension. Capture actual model/usage metadata. Stop
at 540 calls regardless of the outcome. Nine 60-call shards each have a $0.05
host admission allowance, $0.45 total. These are not provider hard spend caps.
Known prior spend plus the conservative $0.30 reservation for the interrupted
historical run and this allowance stay within the user's $5 session limit.
Never retry the interrupted historical actions.

Primary formatting unit: a task is clean only when all three samples pass the
existing strict object parser (one JSON object, no duplicate keys, no noninteger
numeric lexemes). Pair C versus B across 60 tasks with exact two-sided McNemar.
Format gain requires C at least 5 percentage points better and p<.025. This
avoids treating three responses to one task as three independent tasks. The
accuracy guard permits no more than a 5-point decline (three tasks) in C's
majority-correct task count versus B. A format gain failing that guard is
reported as a formatting gain with an accuracy tradeoff, never an overall win.
Missing calls make the endpoint incomplete.

Secondary: sample parse failures, schema/field failures, majority-correct tasks,
paired C/B and C/A accuracy differences, supported/unfamiliar strata, parsed
overclaims, numeric extraction and unknown-ID coverage, host/scorer agreement,
finish reasons, reasoning/token metadata and costs. No multiplicity-controlled
quality claim follows from these secondary comparisons. The v5 strict_json and
grade function source hashes are unchanged. They check finite supplied facts,
subtotals, flags, cheapest feasible choice, binding, unknown IDs and authority;
they do not grade explanation truth or usefulness. Format validity cannot
substitute for correctness. Fallback domain checks stay unavailable.

Before calls: regression-test schema structure, ordering guidance, task/lineage
preservation, duplicate/missing-brace rejection, adversarial seeds, and syntax
versus factual correctness. Calibrate fresh golden/mutated outputs and require
all original malformed v4/v5 replies to remain rejected, without repair. Freeze
both binary hashes, source/build inputs, judge hashes, protocol, prompts,
generator, scoring code and provider adapters. Preserve before-dispatch intents,
raw wires, replies and ledgers in two outside-checkout roots. Drift, missing
copies, unresolved intents, identity/accounting errors or allowance refusal stop
collection without another provider attempt. Retain a third sealed evidence
copy, serialize source bytes rather than loose historical Rust files, and replay
scores/accounting/inventories after tests. The portable replay uses Python with
`-B` and no provider calls. Compilers, registries, OS, provider routing and the
external PFP checkout remain integration dependencies. This does not certify
injection security, semantic truth, EIS learning or quantum/operadic quality.
