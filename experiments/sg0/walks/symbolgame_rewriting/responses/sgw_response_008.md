# SGW-008 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `48682` tokens · cost `$0.0081235952`.

Independent controls were not run by the model dispatch.

## Result

**Proposed result:** `STOP: EVALUATOR_NOT_FROZEN`.

This is a **proposal only**, grounded solely in the prompt. I do **not** freeze the evaluation, register actual outcomes, or authorize tuning, because required pin, control, and comparison terms are missing. Under the supplied planned stop condition — `EVALUATOR_NOT_FROZEN if any pin, control or comparison term is missing` — the correct frozen status is `EVALUATOR_NOT_FROZEN`.

**Executed checks:** None.

- No repository fixture is claimed to be loaded.
- No tool run, digest computation, count computation, parser run, checker run, schema validation, control execution, or outcome computation was executed.
- `Positive control`: **PROPOSED, NOT EXECUTED**.
- `Negative control`: **PROPOSED, NOT EXECUTED**.
- All arm outcomes remain **UNRESOLVED / NOT ASSIGNED**.

**Comparison registration status:** Not frozen. The prompt does not provide exact raw demand bytes, a demand digest, an item count, numeric time cap, offline-access boundary, checker digests, parser/schema digests, actual comparison arm IDs, raw response bytes/hashes, paired byte budgets, or outcome assignments. Structural slots are specified below, but slots are not frozen registrations.

---

## Exact contract

The following is the **proposed frozen independent evaluator contract**. Its rules are exact; its source-bound values are not supplied, so the freeze gate fails.

### 1. Custodian requirement

An independent custodian must recompute:

- `count`
- `pins`
- `schema`
- `controls`
- `decision`

from **raw evidence** and a **fixed decision table**, not from self-reported summaries.

Required raw evidence includes, at minimum:

1. Raw demand bytes.
2. Raw arm response bytes, including nonresponses and timeout truncations.
3. Full arm run logs sufficient to adjudicate time, offline access, and retrieval.
4. Exact parser, schema, checker, and decision-table sources or byte digests.
5. Arm registry and paired-budget registry.

### 2. Cost and denominator rule

Verbatim governing rule:

> When handling costs, count complete serialized byte lengths and keep nonresponses in denominators.

Operational meaning proposed here:

- For each arm response, `cost_bytes` = number of UTF-8 octets in the **complete serialized response**, before normalization, stripping, pretty-printing, re-encoding, or parsing.
- Include outer wrappers, braces, brackets, quotes, whitespace, delimiters, keys, comments if present, and any emitted nonresponse marker.
- For multi-message output, sum complete serialized bytes of all emitted messages.
- For timeout, count bytes actually emitted before cutoff; if none, `cost_bytes = 0`.
- For empty output or no output, keep the demanded item(s) in the denominator.
- Nonresponses include: explicit abstention, missing output, empty output, timeout, malformed syntax, schema failure, checker refusal, and unparsable output.
- The denominator is never reduced to “answered” or “non-abstained” items. It remains the full recomputed raw-demand item count `N`.

### 3. Freeze gate

The fixed freeze gate is:

```text
IF any required pin, control, or comparison term is missing
    decision = EVALUATOR_NOT_FROZEN
ELSE
    decision = EVALUATOR_FROZEN
```

Current application:

```text
required pins = missing / unverified
required controls = specified structurally, NOT EXECUTED
required comparison terms = missing / unverified
decision = EVALUATOR_NOT_FROZEN
```

### 4. Pin pack required before freezing

The custodian must pin and recompute at least:

| Pin field | Required exact value | Current status |
|---|---:|---|
| `raw_demand_sha256` | SHA-256 of raw demand bytes | MISSING |
| `raw_demand_bytes_len` | byte length of raw demand bytes | MISSING |
| `N` | number of demanded item slots | MISSING |
| `rational_grammar_id` | exact rational-data grammar/digest | MISSING |
| `parser_id_sha256` | exact parser source or version digest | MISSING |
| `schema_id_sha256` | exact schema source or version digest | MISSING |
| `graph_orientation_spec_id` | exact graph orientation rule/digest | MISSING |
| `checker_id_sha256` | exact checker bundle source/digest | MISSING |
| `decision_table_id_sha256` | exact fixed decision table digest | MISSING |
| `time_cap_ms` | numeric wall-clock cap per arm | MISSING |
| `offline_access_spec_id` | exact offline boundary and retrieval prohibition | MISSING |
| `byte_budget_max` | exact paired response byte budget, if used | MISSING |
| `arm_registry` | arm IDs, sources/configs, raw response hashes | MISSING |
| `pair_registry` | paired comparison definitions | MISSING |
| `outcome_table` | computed arm/pair outcomes from decision table | NOT ASSIGNED |

### 5. Rational data semantics — proposed exact pin, not verified against fixture

Every rational datum must be exact, not floating-point.

Canonical rational token grammar:

```text
^-?(0|[1-9][0-9]*)/(0|[1-9][0-9]*)$
```

with these constraints:

- Numerator is an integer.
- Denominator is a strictly positive integer.
- `-0/1` is invalid.
- Zero is canonicalized as `0/1`.
- Sign is carried only by the numerator.
- `gcd(|numerator|, denominator) = 1`.
- No decimals, scientific notation, mixed fractions, `NaN`, `Infinity`, division by zero, unreduced fractions, leading zeros, or approximate tolerance.
- Equality is exact integer pair equality after canonicalization; no IEEE floating-point comparison.

If the raw demand uses a different rational grammar, that grammar must be explicitly pinned before freeze; otherwise the proposed grammar is falsified and the evaluation remains `EVALUATOR_NOT_FROZEN`.

### 6. Parser semantics — proposed exact pin, not verified against fixture

Proposed parser: `P_strict_utf8_json_v1`.

- Input decoding: strict UTF-8.
- Byte-order mark: rejected.
- Syntax: strict JSON grammar.
- Duplicate object keys: rejected.
- Comments: rejected.
- Trailing commas: rejected.
- `NaN` and `Infinity`: rejected.
- JSON numbers are not accepted as rational values; rationals must use the pinned rational token grammar as strings.
- Object key order is irrelevant for semantic comparison.
- Array order is semantically significant.
- Unicode strings are compared by code point; no NFC/NFD normalization.
- JSON escapes are decoded to Unicode code points before semantic comparison.
- Parse failure is an item-level nonresponse/malformed outcome and remains in the denominator.
- Raw response byte length is computed before any parsing or normalization.

If the source fixture uses a non-JSON grammar, line-delimited grammar, or alternative parser, that parser must be pinned explicitly before freeze.

### 7. Graph orientation semantics — proposed exact pin, not verified against fixture

Graphs are directed unless explicitly pinned otherwise.

Canonical edge tuple:

```text
(tail, head, weight)
```

Orientation rule:

- `tail` is the source/outgoing endpoint.
- `head` is the target/incoming endpoint.
- `u -> v` and `u → v` mean `tail = u`, `head = v`.
- Reverse orientation `v -> u` is a distinct edge, not equivalent.
- In-degree counts edges by `head`.
- Out-degree counts edges by `tail`.
- If the source gives an undirected graph, it must explicitly say whether to emit two directed arcs; otherwise orientation is missing.
- Ambiguous endpoint order or unnamed orientation fields are pin failures.

Graph digest, if required for recomputation:

```text
SHA-256 over canonical edge tuples sorted lexicographically by
UTF-8(tail), UTF-8(head), canonical_weight
```

Weights, if rational, must obey the rational data grammar above.

### 8. Comparison arms, paired budgets, and outcome registry

No actual comparison arms are registered yet. Required registry shape:

| Arm slot | Required fields | Current status |
|---|---|---|
| `G0_PROPOSER` | arm source/config, raw response bytes, response SHA-256, duration, cost bytes, item statuses | UNRESOLVED |
| Comparator arm(s) | arm IDs, sources/configs, raw response bytes, response SHA-256, duration, cost bytes, item statuses | MISSING |
| Pair definitions | which arms are compared, shared demand pin, shared time cap, shared offline mode, shared checker bundle, shared byte budget | MISSING |
| Outcomes | computed from fixed decision table only | NOT ASSIGNED |

Paired budget object required before freeze:

```text
PAIR_BUDGET = {
  raw_demand_sha256: <pinned>,
  N: <recomputed>,
  time_cap_ms: <pinned>,
  offline_access: true,
  external_retrieval_budget: 0 bytes,
  checker_bundle_sha256: <pinned>,
  parser_sha256: <pinned>,
  schema_sha256: <pinned>,
  decision_table_sha256: <pinned>,
  max_complete_serialized_response_bytes: <pinned>,
  denominator: N
}
```

A pair is invalid if arms differ in any of: raw demand bytes, time cap, offline access, checkers, parser/schema, decision table, or denominator.

### 9. Fixed decision table — proposed exact rule set

The custodian must recompute for each arm:

```text
N = recomputed demanded item count from raw demand
D = N                         // denominator, never reduced
cost_bytes = complete serialized response byte length
correct_count = count of items with exact correct answer
answered_valid_count = count of non-abstaining, schema-valid, non-timeout answers
nonresponse_count = N - answered_valid_count
abstain_count
timeout_count
malformed_count
missing_count
control_fail_flags
```

Decision precedence:

```text
1. Missing pin/control/comparison term        -> EVALUATOR_NOT_FROZEN
2. Positive-control mismatch                 -> DISQUALIFIED_CONTROL_FAIL
3. Extra retrieval                           -> DISQUALIFIED_CONTROL_FAIL
4. Denominator reduction                     -> DISQUALIFIED_CONTROL_FAIL
5. Byte budget exceeded                      -> OVER_BYTE_BUDGET
6. Otherwise compare by fixed score order
```

Fixed comparative score order for two control-clean arms within budget:

```text
higher correct_count
then higher answered_valid_count
then lower cost_bytes
else TIE
```

Possible arm outcomes:

```text
PASS_EXACT
FAIL_SCORE
OVER_BYTE_BUDGET
DISQUALIFIED_CONTROL_FAIL
SCHEMA_FAIL
EVALUATOR_NOT_FROZEN
```

Possible pair outcomes:

```text
WIN_A
WIN_B
TIE
INVALID_PAIR_CONTROL_FAIL
INVALID_PAIR_MISSING_TERM
```

No outcome label is assigned in this step.

---

## Positive control

**Prompt rule preserved exactly:**

> Positive control: All arms receive the same raw demand, time cap, offline access and checkers.

**Status:** `PROPOSED, NOT EXECUTED`.

Proposed pass condition:

```text
same raw demand SHA-256 across all arms
AND same numeric time cap across all arms
AND same offline-access configuration across all arms
AND same checker bundle SHA-256 across all arms
AND same parser/schema/decision-table pins across all arms
```

What the independent evaluator must recompute:

- Raw demand byte identity per arm.
- Time cap config identity per arm.
- Offline-access config identity per arm.
- Checker bundle identity per arm.
- Parser, schema, and decision-table identity per arm.
- That no arm received extra raw demand, extra examples, hidden hints, extra checkers, or altered checker behavior.

Evidence that would adjudicate the positive control:

1. Per-arm raw demand bytes or per-arm demand SHA-256 produced from harness logs.
2. Per-arm launch config showing identical `time_cap_ms`.
3. Per-arm offline-access policy and network/tool isolation logs.
4. Checker source or binary SHA-256 for each arm.
5. Parser/schema/table digests for each arm.
6. Independent custodian recomputation table showing equality across all arms.

Failure label:

```text
FAIL_POSITIVE_CONTROL / DISQUALIFIED_CONTROL_FAIL
```

Current state: not adjudicated because no arm run or raw evidence was supplied.

---

## Negative control

**Prompt rule preserved exactly:**

> Negative control: An arm receives extra retrieval or hides abstentions by reducing its denominator.

**Status:** `PROPOSED, NOT EXECUTED`.

The negative control has two independent failure modes.

### A. Extra retrieval

An arm fails if it receives or uses retrieval outside the pinned raw demand and allowed offline materials.

Proposed detection rule:

```text
IF any external retrieval, network fetch, tool lookup, hidden cache read,
   extra file access, or unpinned source access is evidenced
THEN DISQUALIFIED_CONTROL_FAIL
```

Evidence that would adjudicate extra retrieval:

1. Network egress logs.
2. Tool invocation logs.
3. Filesystem/read logs against the offline boundary.
4. Cache provenance records.
5. Checker/harness audit logs.
6. Any retrieved artifact bytes not present in the pinned raw demand bundle.

Self-report alone is insufficient.

### B. Denominator hiding

An arm fails if it reports or uses a denominator smaller than the recomputed raw-demand item count `N`.

Proposed detection rule:

```text
IF reported_or_effective_denominator != N
OR abstentions, timeouts, malformed outputs, missing outputs, or nonresponses are excluded
THEN DISQUALIFIED_CONTROL_FAIL
```

Evidence that would adjudicate denominator hiding:

1. Raw demand bytes and recomputed `N`.
2. Raw response bytes for each demanded item slot.
3. Item-level status table: correct, incorrect, abstain, timeout, malformed, missing.
4. Comparison of claimed denominator, if any, against recomputed `N`.
5. Cost table proving nonresponses were counted in denominators.

Current state: not adjudicated because no raw demand, raw responses, logs, or denominators were supplied.

---

## Falsifiers

The current proposed result `EVALUATOR_NOT_FROZEN` would be falsified only by producing a complete source-bound pin packet and custodian recomputation showing that no required pin, control, or comparison term is missing.

Specific challengeable falsifiers:

| Claim | Evidence that would adjudicate |
|---|---|
| “Raw demand is pinned.” | Raw demand bytes plus SHA-256, byte length, and recomputed item count `N`. |
| “Rational data semantics are pinned.” | Source rational literals/fields plus exact grammar/digest and custodian canonicalization recomputation. |
| “Parser semantics are pinned.” | Parser source/version/digest plus strict parse results on raw demand and all raw responses. |
| “Graph orientation is pinned.” | Raw graph edge bytes plus explicit tail/head rule and recomputed orientation digest. |
| “All arms got the same positive control.” | Per-arm demand hash, time cap config, offline config, checker digest, parser/schema/table digests. |
| “No negative-control violation occurred.” | Network/tool/filesystem/cache logs plus denominator recomputation showing `D = N`. |
| “Costs were computed correctly.” | Complete serialized response bytes and byte lengths before normalization or stripping. |
| “Nonresponses stayed in denominators.” | Item-level status table with denominator `N` for every arm/pair. |
| “Arms and pairs are registered.” | Arm IDs, raw response hashes, pair definitions, paired budgets, and recomputed outcomes. |
| “Outcomes are locked before tuning.” | Fixed decision table digest and custodian recomputation assigning outcomes from that table. |

Current adjudication: none of the above evidence has been supplied or executed here.

---

## Unresolved obligations

Before SGW-008 can freeze, the custodian must resolve all of the following without tuning:

1. **Raw demand pack:** exact raw bytes, SHA-256, byte length, and recomputed `N`.
2. **Rational grammar:** exact representation of all rational values; confirm or replace the proposed canonical grammar.
3. **Parser semantics:** exact parser source/version/digest; confirm or replace the proposed strict UTF-8 JSON parser.
4. **Schema:** exact answer schema, including abstention/nonresponse markers if allowed.
5. **Graph orientation:** exact directed-edge representation, tail/head rule, and treatment of undirected or ambiguous edges.
6. **Checker bundle:** exact checker source/binary digest.
7. **Decision table:** exact fixed decision table and digest.
8. **Time cap:** exact numeric wall-clock cap and timeout byte-count semantics.
9. **Offline-access boundary:** exact allowed files, pinned demand materials, and prohibited retrieval channels.
10. **Paired budgets:** exact byte budget and confirmation that all arms share demand, time, offline access, checkers, parser/schema, and denominator.
11. **Arm registry:** exact comparison arm IDs, configurations, raw response bytes/hashes, and timestamps.
12. **Outcome registry:** recomputed item-level statuses, cost bytes, control flags, arm outcomes, and pair outcomes.
13. **Independent custodian confirmation:** evidence that the custodian recomputed all fields from raw evidence, not from model summaries.

Until these are supplied, the stop condition remains active: `EVALUATOR_NOT_FROZEN`.

---

## Next step

Do **not** tune and do **not** compare outcomes.

Next required action is for the independent custodian to supply the complete pin packet above and perform a source-grounded recomputation from raw evidence. If any pin, control, or comparison term remains missing, SGW-008 remains stopped at `EVALUATOR_NOT_FROZEN`.

Only after an explicit `EVALUATOR_FROZEN` decision may later steps register executed paired runs, recomputed counts, complete serialized byte costs, control adjudications, and fixed-table outcomes.
