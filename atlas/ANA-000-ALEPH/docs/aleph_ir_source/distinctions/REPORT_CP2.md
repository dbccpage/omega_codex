# MUSE-IR-004 Checkpoint 2 — Finite Quotient Tool + Independent Checker

AuthorityEffect: None. Not pushed. Work confined to `~/workspace/muse_ir004/cp2/`.
Pure Python 3.12.3 stdlib, exact, no floats (float literals rejected at JSON parse).

## Strongest surviving claim

For a schema-v1 `finite_system` input, `quotient.py` emits a receipt whose
partition is the coarsest stable partition (= equivalence classes under
"no distinguishing operation sequence", refusal observable), and
`checker.py` — which does not import the solver — accepts a receipt only
after independently verifying: input digest, block coverage/disjointness,
readout agreement within blocks, transition congruence, realizability of
every image readout/transition by every member state, a distinguishing
witness for **every** pair of distinct blocks (endpoints recomputed by
simulation, must differ in readout or refusal), shortestness and
lexicographic tie-break of each witness (BFS recomputed), and full replay
of the refinement log. Stability + all-pairs witnesses together certify
coarseness; an over-refined partition necessarily fails a witness.

Evidence: solver partition equals an independent brute-force
coarsest-stable-partition oracle (set-partition enumeration) on **654
systems**: all deterministic total 1-op systems with n≤3 and 2-valued
readout (234), seeded n=4 sample (256), all 1-op partial systems n=2 (36),
seeded 2-op total+partial systems n=4 (128). Every receipt also accepted by
the checker. 7,425 assertions, ~0.75 s.

## Strongest failed claim / defect found

No claim survives falsified at delivery, but one real defect was found and
repaired during testing: readout comparison via Python equality conflated
integer `1` with boolean `true`, so refinement split `{a:1}`/`{b:true}` yet
the witness BFS found no distinguishing sequence. All readout comparisons
in solver and checker now use canonical-JSON bytes; the `1` vs `true` case
is a retained regression test (`edge_cases` in `test_cp2.py`). A second
test defect (a "tampered log" mutation that was actually a no-op because
one refinement step already reaches the final partition) was replaced with
a signature tamper the checker does reject.

## Smallest witness

`fixtures/dts_len2.json` (6 states, 1 total op): blocks
`[[a],[a1],[b,b1,bad],[good]]`; states `a`/`b` agree on readout and after
one `f`, and are first distinguished by the length-2 word `["f","f"]`
(`a→a1→good[1]` vs `b→b1→bad[0]`). Receipt verified by checker
(4 blocks, 6 witnesses, work_used 28).
`fixtures/redundant.json` (5 states, 2 readouts, total + partial ops):
blocks `[[a,a_copy],[b,b_copy],[sink]]`, refusal image `reset: null` on
non-`b` blocks; receipt verified (3 blocks, 3 witnesses, work_used 10).

## What was built

- (4) `SPEC.md` + `schema_v1.json` — versioned input spec v1: finite
  carrier (empty carrier **rejected**, not vacuous), named readouts
  (state → JSON scalar) with per-readout equality declaration
  (`exact_json_scalar` only), operations total/partial with explicit
  refusal semantics (`none_total` / `missing_transition_is_refusal`;
  missing transition = observable refusal, empty-domain partial op refuses
  everywhere). Missing/unknown fields, duplicate states/ops/JSON keys,
  transitions outside the carrier, missing readout entries, and floats are
  rejected. `kind` must be `"finite_system"`; finite samples of an infinite
  system are rejected as insufficient for a coarseness claim.
- (5) `quotient.py` — partition refinement (readout signature + transition
  signatures incl. refusal token `null`), receipt with sha256 canonical
  input digest, blocks, block-level readout/transitions, shortest
  distinguishing sequence for every block pair (BFS, lexicographic op
  tie-break, observed endpoints), replayable refinement log. Budget is a
  required explicit `--budget N`; exhaustion emits
  `status: "BUDGET_EXHAUSTED"` with no blocks/witnesses and exit 3 — never
  success.
- (6) `checker.py` — input + receipt only, no solver import; validation,
  simulation, BFS, and log replay reimplemented from the spec. Exit 0
  accept / 2 reject with JSON reason / 1 usage-IO. Rejects altered input
  (digest), false endpoints, missing block/state/witness, over-refined
  partition (witness failure), invalid op in witness, non-shortest
  witness, tampered refinement log, and budget-exhausted receipts — each
  covered by a mutation test.
- `test_cp2.py` — exhaustive/sampled comparison vs brute force, mutation
  tests, invalid-input tests, edge cases (zero ops, empty-domain partial,
  `1` vs `true`, lex tie-break, refusal witness), fixture verification,
  CLI round-trip incl. exit codes.

## Paths

- `~/workspace/muse_ir004/cp2/SPEC.md`
- `~/workspace/muse_ir004/cp2/schema_v1.json`
- `~/workspace/muse_ir004/cp2/quotient.py`
- `~/workspace/muse_ir004/cp2/checker.py`
- `~/workspace/muse_ir004/cp2/test_cp2.py`
- `~/workspace/muse_ir004/cp2/fixtures/dts_len2.json` (+ `.receipt.json`)
- `~/workspace/muse_ir004/cp2/fixtures/redundant.json` (+ `.receipt.json`)
- `~/workspace/muse_ir004/cp2/REPORT.md` (this file)

## Commands and outcomes

```
python3 quotient.py fixtures/dts_len2.json fixtures/dts_len2.receipt.json --budget 100000
  -> {"status":"SUCCESS","work_used":28, digest sha256:6ffe4ae4...} exit 0
python3 quotient.py fixtures/redundant.json fixtures/redundant.receipt.json --budget 100000
  -> {"status":"SUCCESS","work_used":10, digest sha256:84466925...} exit 0
python3 checker.py fixtures/dts_len2.json fixtures/dts_len2.receipt.json
  -> {"status":"ACCEPTED","blocks":4,"witnesses":6} exit 0
python3 checker.py fixtures/redundant.json fixtures/redundant.receipt.json
  -> {"status":"ACCEPTED","blocks":3,"witnesses":3} exit 0
python3 test_cp2.py
  -> {"status":"ALL_TESTS_PASSED","assertions":7425,"elapsed_ms":754,
      "systems":{"exhaustive_total_n<=3":234,"sampled_n4":256,
                 "exhaustive_partial_n2":36,"two_op_sample_n4":128},
      "total_systems_compared":654} exit 0   (run repeatedly, stable)
```

## Trusted components

Trusted: `checker.py` + `SPEC.md` semantics, Python stdlib `json`/`hashlib`
(canonicalization + sha256), and — for the test evidence only — the
brute-force oracle in `test_cp2.py`. Not trusted: `quotient.py` (its output
is only ever believed via the checker), fixture receipts (re-verified, and
the test suite checks stored receipts equal fresh solves). The checker
shares no code with the solver, but both were written against the same
spec by the same author; a spec-level misreading (e.g. of refusal
observability) would not be caught by this pairing.

## Sizes

| file | lines | bytes |
|---|---:|---:|
| quotient.py | 424 | 15,856 |
| checker.py | 469 | 19,851 |
| test_cp2.py | 495 | 20,402 |
| SPEC.md | 166 | 8,933 |
| schema_v1.json | 1 | 2,124 |
| fixtures/dts_len2.json | 1 | 407 |
| fixtures/dts_len2.receipt.json | 490 | 7,206 |
| fixtures/redundant.json | 1 | 616 |
| fixtures/redundant.receipt.json | 233 | 3,705 |

Receipt size grows as O(blocks²) witnesses + O(iterations × states)
refinement log; fine at checkpoint scale, the first thing to bound if
carrier size grows.

## Next obligation

Held-out evaluation on systems not authored here (the fixtures are
held-out-*ready*, not held out), and a stated scaling bound: witness count
is quadratic in blocks and the log is linear in iterations × states, so
either cap carrier size in the spec or make witnesses/log optional-but-
checkable above a threshold. Nondeterministic or infinite systems remain
out of scope by design (rejected, §1 of SPEC.md) until a spec v2 prices
them explicitly.
