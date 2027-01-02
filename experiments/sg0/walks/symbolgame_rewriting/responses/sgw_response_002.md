# SGW-002 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `11636` tokens · cost `$0.0025653016`.

Independent controls were not run by the model dispatch.

## Result

**Step:** SGW-002 of 50, Generation G0.
**Result status:** `PROPOSED_NOT_CLOSED`.

### Proposed results, not executed checks

1. **Replay-only binding proposed.**
   The offline proposer is bound to a read-only, content-addressed replay interface:
   - no live repository reads;
   - no mutable evaluator, cache, dependency, corpus, or fixture access;
   - no network access;
   - no proposer authorship of pins;
   - every proposer claim must cite replayed evidence only.

2. **Pin ledger opened; actual pin values not asserted.**
   The prompt does not supply independently authored evaluator, cache, dependency, or corpus pin bytes, digests, lengths, file paths, versions, receipts, or fixture contents. Therefore no actual pin values are recorded here. Any concrete hash, byte length, version, or fixture claim would be invented.

   | Pin class | Required independent-custodian content | G0 recorded value |
   |---|---|---|
   | Evaluator / checker pin | Complete serialized evaluator/checker bytes, complete serialized fixed decision-table bytes, byte lengths, named digest algorithm and digest, execution/runtime requirements | `REQUIRED_NOT_SUPPLIED` |
   | Cache pin | Complete replay-cache manifest and content identity sufficient to recompute cache immutability | `REQUIRED_NOT_SUPPLIED` |
   | Dependency pin | Complete dependency closure and runtime identity sufficient to recompute execution environment | `REQUIRED_NOT_SUPPLIED` |
   | Corpus / input pin | Complete corpus and pinned-input raw bytes or content-addressed raw evidence sufficient to recompute immutability | `REQUIRED_NOT_SUPPLIED` |

3. **Planned stop condition remains armed, not triggered.**
   `EVALUATOR_DRIFT` applies if identity or access separation fails. No identity or access-separation computation has been executed in this prompt.

### Executed checks

**None.**
No positive control was executed. No negative control was executed. No checker was reopened. No substituted checker was tested. No hash, byte length, count, schema check, parser result, graph check, or decision-table lookup was computed. **No repository fixture has been loaded.**

---

## Exact contract

This section states the proposed binding contract under the frozen independent-evaluator requirement. It does not assert unverified source facts.

### 1. Independent evaluator authority

The independent custodian evaluator must recompute, from raw evidence and the fixed decision table:

1. **Count** of items, responses, nonresponses, parse outcomes, schema outcomes, and control outcomes.
2. **Pins** for evaluator/checker, fixed decision table, replay cache, dependency closure, corpus, and pinned inputs.
3. **Schema** validity, including rational-data form, parser status, and graph orientation.
4. **Controls**, including the positive and negative controls below.
5. **Decision** under the fixed decision table, with stop condition `EVALUATOR_DRIFT` if identity or access separation fails.

The evaluator must not accept proposer-authored summaries as evidence. It must recompute from raw evidence.

### 2. Byte-length and handling-cost semantics

When handling costs are computed:

- Count **complete serialized byte lengths**, not token counts, character counts, parsed-object sizes, or trimmed payload lengths.
- A complete serialized byte length includes all bytes in the serialized artifact as defined by the pinned input/manifest, including framing, delimiters, and explicit nonresponse markers if those are part of the serialized artifact.
- **Keep nonresponses in denominators.** Nonresponses must not be filtered out before computing counts, rates, averages, or cost ratios.
- The fixed decision table determines which serialized byte lengths enter which numerator fields; in all denominator calculations, every scheduled item remains counted.

All such cost quantities are rational data, not floating-point values.

### 3. Rational data

Any rational datum used in this game is an exact rational:

- representation: reduced `n/d`;
- `n` and `d` are integers;
- `d > 0`;
- `gcd(|n|, d) = 1`;
- integer `k` is `k/1`.

Comparison must be exact, e.g. by cross-multiplication. No floating-point arithmetic, rounding, approximate equality, locale-dependent decimal separators, `NaN`, or `Infinity` is permitted. Decimal strings are rational only if the pinned parser/decision table explicitly defines decimal-to-rational conversion; otherwise they are parse errors.

### 4. Parser semantics

The pinned parser is deterministic and strict:

- It operates on raw serialized bytes.
- It returns either one canonical parsed value or an explicit parse-error outcome.
- Parse errors are counted and retained in denominators; they are not dropped.
- Lenient recovery, implicit coercion, duplicate-key acceptance, comments, trailing garbage, silent truncation, or unpinned normalization are not permitted unless explicitly authorized by the fixed decision table.
- Canonicalization affects equality and schema checks only; handling-cost byte lengths are computed from the original complete serialized bytes.
- For declared text fields, invalid UTF-8 is a parse error unless the pinned grammar specifies another encoding.

### 5. Graph orientation

Any graph datum is directed unless the pinned schema explicitly declares otherwise:

- An ordered edge `(u, v)` means `u -> v`.
- The reverse edge `v -> u` is not implied.
- Undirected adjacency must be represented by two explicit directed arcs, `(u, v)` and `(v, u)`, when the schema permits undirected semantics.
- Out-neighbors are computed by outgoing arcs; in-neighbors by incoming arcs.
- Parallel edges are distinct only if the pinned schema permits multiedges.
- Graph equality includes orientation and edge identity.
- No orientation is inferred from visual layout, neighbor order, or path names.

### 6. Replay-only interface

The proposer may read only replayed, pinned evidence. The proposer must not:

- author or modify evaluator/checker bytes;
- author or modify pins;
- read or write live repository fixtures;
- mutate cache, dependency, corpus, or input state;
- bypass the independent evaluator;
- claim that a control was executed unless the computation is shown entirely in the prompt.

Access separation is part of identity: if the proposer can alter or directly inspect unpinned live state, the independent evaluator must stop with `EVALUATOR_DRIFT`.

---

## Positive control

**Control statement:** Reopening the pinned checker and input yields identical immutable inputs.

**Status:** `NOT EXECUTED`.

### Required procedure for adjudication

The independent evaluator must:

1. Reopen the pinned checker bytes and the pinned input bytes.
2. Recompute complete serialized byte lengths and named digests for both.
3. Compare those recomputed identities against the independently authored pin ledger.
4. Recompute parser outcome, schema validity, rational-data form, graph orientation if applicable, count contributions, cost contributions, and decision-table row.
5. Verify that the reopening path is read-only and replay-only.

### Evidence that would adjudicate this control

Sufficient evidence would include:

- the pinned checker complete serialized bytes or content-addressed raw equivalent;
- the pinned input complete serialized bytes or content-addressed raw equivalent;
- recomputed byte lengths and digests;
- the independently authored pin values;
- the fixed decision table bytes and the row applied;
- parser/schema/count/cost recomputation;
- access-separation evidence showing no mutable or live-repository path was used.

**Pass condition:** all reopened identities and recomputations match the pins and decision table.
**Fail condition:** any byte mismatch, length mismatch, digest mismatch, parser/schema mismatch, mutable access, or access-separation failure.
**Stop condition on failure:** `EVALUATOR_DRIFT`.

---

## Negative control

**Control statement:** Substitute a checker with the same name but different bytes.

**Status:** `NOT EXECUTED`.

### Required procedure for adjudication

The independent evaluator must:

1. Present or construct a substitute checker with the same displayed name as the pinned checker.
2. Ensure the substitute checker bytes differ from the pinned checker bytes.
3. Require the identity check to fail on byte-level/content-level identity, not on name.
4. Recompute the decision from the fixed decision table.
5. Confirm that access separation prevents the proposer from replacing, approving, or masking the substitution.

### Evidence that would adjudicate this control

Sufficient evidence would include:

- original pinned checker bytes, length, and digest;
- substitute checker bytes, length, and digest;
- proof that the name is identical;
- proof that the bytes differ;
- evaluator identity-check result;
- applied decision-table row;
- access-separation evidence showing the substitution could not be accepted by the proposer or hidden by mutable state.

**Expected outcome:** rejection and `EVALUATOR_DRIFT`.
**Fail condition:** same-name substitution passes, is treated as equivalent by name only, or is not detected by byte-level/content-level pin checking.
**Stop condition on failure:** `EVALUATOR_DRIFT`.

---

## Falsifiers

This G0 response is falsified, and the stop condition requires `EVALUATOR_DRIFT`, if any of the following occur:

1. **Invented pins.** Any evaluator, cache, dependency, corpus, input, digest, byte length, version, or fixture value is asserted without custodian-authored raw evidence.
2. **False execution claim.** Any control is described as executed without a computation shown entirely in the prompt.
3. **Fixture claim.** Any statement that the repository fixture has been loaded.
4. **Name-based identity.** A checker is accepted because its name matches despite different bytes.
5. **Positive-control failure.** Reopening pinned checker/input does not yield identical immutable bytes and recomputed results.
6. **Negative-control failure.** A same-name, different-byte checker does not trigger rejection and `EVALUATOR_DRIFT`.
7. **Access-separation failure.** The proposer can read live unpinned repository state or mutate evaluator/cache/dependency/corpus/input state.
8. **Cost-counting failure.** Handling costs use tokens, characters, parsed sizes, trimmed payloads, or answered-only subsets instead of complete serialized byte lengths with nonresponses retained in denominators.
9. **Rational-data failure.** Floating point, rounding, approximate equality, non-reduced rationals without canonicalization, or unpinned decimal coercion is accepted.
10. **Parser failure.** Lenient parsing, duplicate-key acceptance, silent truncation, trailing-garbage acceptance, or dropping parse errors from denominators is accepted.
11. **Graph-orientation failure.** `(u, v)` is treated as implying `v -> u`, undirected edges are inferred without explicit arcs, or traversal/equality ignores orientation.
12. **Non-recomputation.** The independent evaluator accepts proposer summaries instead of recomputing count, pins, schema, controls, and decision from raw evidence and the fixed decision table.

---

## Unresolved obligations

Before SGW-002 can close, the independent custodian must supply or execute:

1. **Independently authored evaluator/checker pin**, including complete serialized bytes, byte length, named digest algorithm and digest, and fixed decision-table bytes.
2. **Independently authored cache pin** sufficient to verify cache immutability.
3. **Independently authored dependency pin** sufficient to verify runtime/package closure immutability.
4. **Independently authored corpus/input pin** sufficient to verify corpus and pinned-input immutability.
5. **Access-separation evidence** showing the offline proposer is limited to the replay-only interface.
6. **Positive-control execution** with all computations shown entirely in the relevant prompt/record.
7. **Negative-control execution** with same-name different-byte substitution and all computations shown entirely in the relevant prompt/record.
8. **Decision-table application** producing `PASS` or `EVALUATOR_DRIFT` from recomputed evidence.

Until those are supplied, all pin values remain `REQUIRED_NOT_SUPPLIED`, and no repository fixture is considered loaded.

---

## Next step

Custodian-only: issue the independently authored pin bundle and execute the positive and negative controls from raw evidence and the fixed decision table.

- If either identity or access separation fails, stop with `EVALUATOR_DRIFT`.
- If both controls pass with complete shown computations, SGW-002 may be closed and the sequence may proceed to SGW-003.
- The offline proposer must not advance on self-certified pins or unexecuted controls.
