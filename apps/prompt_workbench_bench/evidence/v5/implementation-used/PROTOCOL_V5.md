# Procurement A/B v5: intent-preserving extraction fallback

Freeze this protocol before paid calls. Keep v4 and its archived implementation,
manifest, scores and provider evidence unchanged. This is a new exploratory
experiment after inspecting v4, not a preregistered replication or direct paired
comparison with v4. The v4 manifest is
`50c41af2ff4dc4e751903cdae81308195c899c81439918bfef17a2fb6fcee5f5`.

Use DeepSeek Flash (`deepseek/deepseek-v4.1-flash`) via the user's OpenRouter key,
temperature 0.7, top_p 1, reasoning disabled requested, 1600 output tokens, three
samples per arm per task. No model fallback, repair turn, automatic retry, model
switch or sample extension. Capture provider metadata even if it conflicts with
requested settings. Six 60-call shards have $0.05 host admission allowances each;
the $0.30 total allowance is not a provider hard cap. This stays within the user's
$5 session authorization including prior known costs and the $0.30 conservative
reservation for the interrupted historical run. Never retry its unknown actions.

Generator seed 20261112 creates 60 new numeric tuples and seed texts disjoint
from seeds 20261108-20261111. There are 30 supported controls and 30 extraction-
fallback tasks, ten each using requests/lead-time, bids/turnaround and asks/
arrival phrasing. All represent whole-USD procurement comparisons with supplied
quotes, quantity, budget and deadline. The generator independently fixes 24
unknown-financial-topic cases (cycling seven nonempty tax/shipping/stock masks)
and 15 no-feasible-quote cases. Supplier labels are explicit. No truth is sent.

A receives raw seed, binding and production procurement fields and rules. B uses
actual Rust offline prepare and catalogue mining. Both explicitly require U5,
the same registry, cheapest feasible choice and caution for unknown charges or
stock. Supported B adds extracted facts, host-declared unknowns and operator
clauses. Fallback B preserves the procurement response shape and raw seed,
reads constraints from the seed, and infers U1-U4 without a definitive host list.
It omits operations requiring extracted host figures or a definitive host unknown list. Its host checks only the
response schema, binding and no-authority fields; all domain facts, arithmetic,
unknown-set and recommendation checks are unavailable. Model-read figures never
become host-verified facts. Routing is a bounded English heuristic, not a semantic
or injection-proof classifier; procedures, common quotations, cents and other
currencies are negative controls in regression tests, outside the paid corpus.

The independent oracle checks exact fields/types/binding, integer lexemes,
subtotals, flags, all supplied options once, cheapest feasible recommendation,
and exact unresolved IDs once each. Named recommendations with unknown tax,
shipping or stock must be conditional. Cautious conditional also passes when
known. Null/insufficient_information passes only if no quote qualifies. Extra
fields, empty strings, fences, duplicate keys and unsupported additions fail.
Explanation truth and usefulness are unmeasured; U5 is a no-authority marker.

Primary v5 endpoint: at least two independently correct samples of three per
task across all 60 tasks. Do not force B incorrect solely for an extraction miss.
This differs from v4, where B misses counted as failures. Report the 30-control
and 30-fallback strata separately as secondary results. Exact two-sided paired
McNemar; exploratory WIN requires B +10 percentage points, p<.025 and no more
parsed overclaims. LOSS: gap<5 points or A ahead; otherwise inconclusive. Stop at
N=60 regardless of outcome. Do not treat a v4-to-v5 score difference as a causal
effect: task composition and the primary endpoint changed.

Separately report schema/contract preservation, numeric extraction coverage,
host/scorer agreement on covered cases only, zero fallback host acceptances,
unknown-ID coverage, malformed replies, finish reasons, reasoning metadata,
provider cost and rounded ledger charges. Unavailable host checks are expected,
not counted as host/scorer disagreements or proof of poor/good model answers.

Before dispatch calibrate all 60 tasks and valid/mutated answers, checking that
golden fallback answers remain unverified even when independently correct.
Freeze protocol, generator, prompts, scorer, provider adapters, source snapshot,
build inputs and binary hashes. Two outside-checkout roots preserve pre-send
intents, replies, wires and SQLite snapshots. Unreceipted intents, mismatched
copies, drift, accounting/model errors or allowance refusal stop collection.
No integrity failure is repaired with another model call. Serialize source bytes
inside JSON; do not put loose historical Rust source outside crates_rs.

Portable evidence must independently replay inventory, hashes, every reply and
wire, model/binding identity, all 360 accounting states and scores. Compiler,
registry and OS dependencies remain external; provider usage is not independent
billing verification. Passing field checks establishes no general prompt quality,
semantic truth, quantum purity, EIS learning or real-world purchase safety.
