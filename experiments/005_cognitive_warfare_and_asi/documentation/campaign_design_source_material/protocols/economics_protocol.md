# Controlled economics benchmark v3

Protocol fixed before the recorded run. Owner: this repository. Local, standard
library Python and pinned Lean only. No provider, cloud, database, or engine build.

## Task and controls

Exhaust all 121 reserve states `(a,100-a)`, `0 <= a <= 120`, for the same
individual-nonnegativity claim and simulated-release mandate. All methods get the
identical public model, claim, total, snapshot, units, proof, policy and compute limit.
For every paired trial, the collector acquires the **same total and raw B records**.
Their source and acquired-record digests must match across the three treatments.
Snapshot identifiers are opaque seeded random labels, without the state index.
No method receives the expected label. The harness scores after execution.

The treatment is representation and workflow:

1. Full information: send total and raw B up front; run the competent checklist.
2. Compressed with repair: send total, run the same checklist, request the registered
   B-nonnegative bit, derive it from acquired B, then run the checklist again.
3. Executable obligations: send total, produce and check an underdetermined receipt,
   inspect its open evidence obligation, request the same bit, then evaluate/check again.

Both repair rules are fixed in advance. This experiment measures a known repair,
not discovery or learned proposal ranking. The Boolean's collector still reads B;
compression receives no free observation and no assumed cheaper instrument.
The full-information representation permits reconstruction of a and b. The bit
resolves the target predicate while leaving multiple compatible states.

Use six repetitions per state and seed 731. Shuffle the six method permutations
per state, then use each once: every method occupies each order position twice.
These repeats control order bias; they are not independent institutional samples.
There is one shared proof-preparation call before timing cells. Subsequent calls
use the existing process cache and read/hash the registered source as usual.
The preparation time and checker identity are recorded separately, never charged
to just one treatment. Default one repetition is a smoke run, not the recorded study.

## Separate cost accounts

Each row records acquisition reads and JSON bytes, repair requests, evidence-message
count/bytes, review-material bytes, retained artifact bytes, verdict and authorization.
Byte units are exact canonical UTF-8 JSON lengths. Evidence-message sizes include
the repair request and source/collector metadata. Review material is separately
serialized request plus output at every evaluation. Shared public configuration is
assumed provisioned; repeated review-material bytes are nevertheless reported.
Retained artifacts include final request, both outputs, and evidence messages.
The JSONL newline counts as retained storage. Raw rows/manifests are measurement
overhead and are excluded from treatment storage. No disk write latency is measured.

Disjoint timed phases record wall nanoseconds, process CPU nanoseconds and call count:

| Phase | Work | Stipulated payer |
|---|---|---|
| acquisition | Two synthetic in-memory observation constructions, copying scope and hashing records | collector |
| representation | Copy delivered evidence; derive/hash repair bit | collector |
| initial_decision | Evaluate/checklist total-only presentation | operator |
| repair | Check open obligation where applicable and construct bit request | operator |
| final_decision | Evaluate/checklist final presentation | operator |
| verification_common | Independent enumeration checks target verdict and simulated mandate for all methods, including initial answers | reviewer |
| verification_receipt | Additional institutional receipt replay for executable obligations, at both stages | reviewer |
| serialization | Encode retained artifact, evidence messages and review material | institution |

Task/request construction, Python dispatch, summary generation, harness scoring,
instrumentation and file export are outside phase totals. Totals are accounted work,
not full elapsed campaign time. CPU clock resolution can yield zero for small calls;
timings include timer overhead and machine noise. Bytes, reads, messages and timings
remain separate; no conversion to money or composite winner score is specified.
Transport is serialized local messaging, with no measured network latency or bandwidth.
Payer labels allocate responsibility by stipulation; no money changes hands.

## Output and interpretation

Run from the repository root:

```powershell
cargo run --locked --manifest-path code/rust/Cargo.toml --bin economics_benchmark -- --repetitions 6 --seed 731 --output economics-new-run
cargo run --locked --manifest-path code/rust/Cargo.toml --bin verify_repository -- --replay-publication economics_v3
```

The output directory must be new. It contains every raw row in execution order,
replayable artifacts in the same order, a summary, source/output hashes, command,
Python/platform identity and proof-checker identity. Partial runs retain artifacts
but no completion manifest. Replay requires complete source/output inventories and nonempty scheduled coverage.
It checks exact public inputs, source/acquisition hashes, transcripts, every count
and byte account, call counts, nonnegative integer clocks, outcomes, authorizations,
and all summary totals against the raw rows. Replay checks byte custody and independent answers;
it does not reproduce wall/CPU timings. This is a local computational accounting
study under trusted synthetic sources. Correctness, expense, institutional welfare,
incentives and biological cognition are separate claims. Report raw results even
when compressed or executable workflows cost more. No superiority is presumed.

The earlier `witnessed_decisions.economics` and its dated receipts remain historical;
they do not implement these controls or the complete separate accounts.

## Review revision — 2026-11-01

V2 did not check design coverage or reconcile all accounts during replay, allowed
an empty manifest/run to pass, exposed state indices in snapshot labels, and
computed the Boolean comparison before entering its representation timer. V3
corrects these issues; the measured Boolean comparison now runs inside that phase.
The v2 data and exact source bytes are retained as historical evidence. Source
checks bind the recorded implementation and tests; changes require a fresh run.
Manifest hashes are custody references, not signatures; no rehashed bundle is
authenticated without an independently trusted manifest.
