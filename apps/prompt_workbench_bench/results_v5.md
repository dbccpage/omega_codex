# v5: extraction fallback fixed; no measured accuracy advantage

The Workbench now preserves the procurement response contract when a bounded
intent detector recognizes a request to compare supplied whole-USD quotations
but the numeric parser cannot read the wording. All 60 fresh tasks retained the
contract. The 30 unfamiliar cases kept their original seed, constraints and
supplier labels, without fabricated host facts or a definitive host unknown set.
Their arithmetic, constraints and recommendations remained unverified proposals.

The fresh experiment did not demonstrate better answer correctness. The frozen
v5 primary score was plain A 51/60 versus Workbench B 48/60 majority-correct tasks
(two correct samples out of three). The observed gap is -5 percentage points,
with three B-only and six A-only successes, exact two-sided McNemar p=0.5078125.
The predeclared rule labels this LOSS. This is not evidence of a statistically
established general disadvantage, nor a reason to extend the fixed sample.

| Majority-correct tasks | A: plain | B: Workbench |
|---|---:|---:|
| All 60, v5 primary | 51/60 | 48/60 |
| Supported controls, secondary | 26/30 | 25/30 |
| Unfamiliar phrasing, secondary | 25/30 | 23/30 |

Samples were A 150/180 versus B 125/180 correct overall; supported A 74/90 versus
B 66/90, and unfamiliar A 76/90 versus B 59/90. Parsed overclaim indicators were
A 14 versus B 12 overall, but unfamiliar cases were A 6 versus B 9. These are
parser-dependent flags, not a semantic safety audit.

## What the correction establishes

- The seed stays byte-for-byte intact, with its digest and lineage retained.
- Default preparation omits operators requiring unavailable extracted figures or
  a host-declared unknown list. Explicit requests for such operators refuse with
  a prerequisite explanation. The original supported-template prompt text stays
  unchanged.
- Unread budgets and deadlines are not declared absent on the fallback path.
  The model reads them from the seed under the preserved procurement schema.
- The checker validates schema, binding and no-authority fields, but records
  unavailable domain checks and `FACT_EXTRACTION_UNAVAILABLE`. No fallback sample
  was accepted as passing all host checks, including independently correct ones.
- The ZIP retains the original prompt, partial fact spans, contract, notes,
  lineage, checks and hashes. Probe candidates are separated from a definitive
  host-declared unknown list on this path.

Complete numeric extraction covered 30/60 tasks. The host and independent oracle
agreed on every supported B sample. The topic probes matched the generator's
unknown IDs for all 60 tasks; the fallback matches are diagnostic coverage only,
not verification of the model's unknown list or detector adequacy in general.

## Remaining result and scope limits

A had one strict parse failure (duplicate key); B had 20 (15 JSON syntax, five
duplicate keys). No reply was fenced. All 360 finish reasons were `stop`, the
largest reported output was 815 tokens under the 1600-token cap, and all usage
records reported zero reasoning tokens. These post-hoc observations do not
support output-limit truncation as the explanation for this run's formatting
failures. They do not isolate why Workbench formatting was less reliable.

The scorer checks finite fields against independent generator truth. It does not
measure explanation truth, usefulness to people, general prompt improvement,
operator efficacy, learned immunity, quantum purity or success on actual
purchases. Intent routing, quotation masking and fact/topic extraction remain
bounded English heuristics; unsupported wording, partial readings, other
currencies, ranges, adversarial text and supplier-specific qualifications remain
limitations. Negative controls are regression cases, not an injection-security
certification. These model calls exercised the real Rust prepare/check bridge
and accounted gateway, rather than a browser or live HTTP-server smoke test.

## Preservation, costs and replay

[v4](results_v4.md) and its capsule are unchanged and replay successfully. V5 uses
fresh seed 20261112, disjoint text/numeric tuples, 30 controls and 30 unfamiliar
cases across three phrasings. V5 grades independently correct fallback answers
without an extraction penalty; v4's frozen endpoint forced misses to fail.
Task composition and endpoint changed, so historical score differences are not
a paired or causal estimate of the fix. No historical reply was regraded.

The [v5 protocol](protocol_v5.md), implementation and inputs were frozen before
paid dispatch. Pushed checkpoint
[468477a838f0](https://github.com/dbccpage/anomalon/commit/468477a838f0c7c966ed2ffecbd18f8361866483)
anchors the [preflight manifest](validation/v5-preflight.json). Manifest SHA-256:
`e28ab57d6e8df4b5348d2bd2bcea7bb112b3c92857ad38012082009867eb4d90`.
The build receipt records source 852f5aed14807881abeb8b2e925e1f10457f0efb plus the
actual dirty source patch, 5648 inputs unchanged across compilation, and binary
SHA-256 `8a452221d98e5fcd73ccfa6c343b722d544e9127a1e5a1da6d07dd48faa90f35`.

All 360 calls settled with requested `deepseek/deepseek-v4.1-flash` identity.
Provider-reported usage totals $0.093125716; per-call rounded ledger charges are
93,312 micro-USD ($0.093312), within six $0.05 host admission allowances. These
are not provider hard caps or independent billing verification. No host repair,
retry, model switch or sample extension was used. The key stayed in `.env` and
is absent from evidence.

[evidence/v5](evidence/v5) contains the frozen source/implementation, inputs,
all replies and provider wires, price snapshots, independent scores and exported
ledger states. Every reply/wire pair matches its outside-checkout mirror; all
six accounting states agree. A third sealed external copy is retained. The
[integrity receipt](validation/v5-integrity.json) replays all 360 calls, hashes,
model bindings, scores and ledger rounding. Compiler/registry/OS dependencies,
the external PFP checkout and provider behavior remain integration dependencies;
the exact executable is retained outside the checkout, not distributed here.

Validation passed 138 Rust tests, eight maintained Python cases, both archived
suites (seven v4/eight v5 cases in isolated copied processes), 45 frontend cases
and 675 offline calibration responses. Both capsules were reverified after the
Python run. Archived copies are repeated version checks, not new model trials.
The republication checklist gate passed. The legacy release checker still
refuses because the baseline lacks `omega_engine_atlas`; it was not modified,
and no standalone release certification is claimed.
