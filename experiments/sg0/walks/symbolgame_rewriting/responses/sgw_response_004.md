# SGW-004 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `15913` tokens · cost `$0.0035264336`.

Independent controls were not run by the model dispatch.

## Result

**Step SGW-004 / G0 — proposed audit result, not executed.**

Separate the verdicts into three independent tracks:

1. **Strict packet-validity track:** raw packet bytes must pass the reviewer-owned strict parser before any mathematical interpretation. A packet with one extra closing bracket or any duplicate key is **PARSE_INVALID**.
2. **Mathematical-witness track:** only for a strictly parsed packet, the reviewer-owned independent Fraction incidence checker recomputes the original problem, defects, dual flow/bounds/gap, and required replay state using exact rational arithmetic.
3. **Replay/state track:** a malformed packet must produce **no state advance**. If either malformed negative control advances state, the step must stop with **CONTROL_FAILURE**.

**Proposed control outcomes:**

| Control | Proposed outcome | Execution status |
|---|---:|---|
| Positive brace-balanced packet | strict parser PASS | **NOT EXECUTED** |
| Positive mathematical witness | independent Fraction checker PASS | **NOT EXECUTED** |
| Negative extra closing bracket | strict parser FAIL; state unchanged | **NOT EXECUTED** |
| Negative duplicate key | strict parser FAIL; state unchanged | **NOT EXECUTED** |
| Lean HostFixtures parity | separately reported only | **NOT LOADED / NOT RUN** |

**Executed checks in this response:** none. No reviewer parser, Fraction checker, candidate host, or Lean HostFixtures repository fixture has been run or loaded here. No control is marked passed or failed.

The historical extra-bracket issue is therefore treated as a **strict syntax defect**, not as evidence that the underlying mathematical calculation is wrong. Conversely, a mathematically valid witness must not repair or override a malformed packet.

---

## Exact contract

The following is the frozen evaluator boundary to apply before any candidate-host result is considered authoritative.

### 1. Input boundary and ordering

Let `P_raw` be the raw packet bytes/text, `W` the claimed mathematical witness, and `S_prev` the prior immutable replay state.

Evaluation order is mandatory:

1. `ParseGate(P_raw)` using the reviewer-owned strict parser.
2. Only if parse succeeds: `SchemaAndRationalGate(AST)`.
3. Only if schema/rational validation succeeds: `FractionRecomputeGate(P, W, S_prev)`.
4. Only if all required recomputations agree: `ReplayStateGate(S_prev, validated_data)`.
5. Candidate-host output is never the sole oracle; it is only a comparison target.

If `ParseGate` fails, steps 2–4 are not used to advance state. The required state transition is:

`S_next = S_prev` with no packet-derived mutation.

A diagnostic rejection log outside game state is permissible; any mutation of canonical game state is not.

### 2. Strict parser semantics

The reviewer-owned parser must parse raw text, not a repaired, normalized, pretty-printed, or host-canonicalized version.

Minimum strict semantics:

- Strict UTF-8 text, no BOM unless the frozen SGW schema explicitly permits one.
- JSON whitespace only: space, tab, LF, CR.
- Top-level value must be a JSON object.
- Delimiter stack discipline:
  - `{` pushes expected `}`; `[` pushes expected `]`.
  - A closing delimiter must match the top of the stack.
  - Closing delimiter with empty or nonmatching stack is `PARSE_ERROR`.
  - Braces/brackets inside JSON strings do not affect delimiter balance.
- After the root object closes, only whitespace may remain.
  - Any trailing `}`, `]`, comma, token, or byte is `PARSE_ERROR`.
- Reject comments, trailing commas, single quotes, unquoted keys, NaN, Infinity, duplicate separators, unescaped control characters, and invalid escapes.
- **Duplicate keys fail at every object level.**
  - Key equality is after JSON string unescaping, so `"a"` and `"\u0061"` are duplicates.
  - No last-wins, first-wins, merging, or overwrite behavior.
- Parser failure must report a stable error code, object path where available, and byte offset or byte span.

Strict-validity acceptance requires the parsed root span to cover exactly the packet text modulo permitted trailing whitespace, with no recovered delimiters and no duplicate-key suppression.

### 3. Rational data contract

All numeric problem data, flow values, bound values, costs, defect quantities, dual quantities, objectives, and gaps must be handled as exact rationals.

Proposed canonical rational encoding:

- A rational is a JSON string matching
  `-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?`
- Integer form `n` means `n/1`.
- Denominator, when present, is positive and nonzero.
- Numerator and denominator are in lowest terms: `gcd(|n|, d) = 1`.
- Reject floating-point decimals, scientific notation, `NaN`, `Infinity`, IEEE floats, binary approximations, and noncanonical rationals unless the frozen SGW schema explicitly defines another exact encoding.

All comparisons and recomputations use exact `Fraction` arithmetic. There is no epsilon tolerance. Equality of rationals is exact cross-multiplication after canonical parsing.

### 4. Graph orientation and incidence

Canonical directed-graph orientation for the independent incidence checker:

- Each directed arc is written `e = (u → v)` with explicit `tail = u` and `head = v`.
- Incidence matrix column for `e`:
  - `A[u, e] = +1`
  - `A[v, e] = -1`
  - all other entries `0`
- Self-loop incidence column is all `0`.
- A reversed arc `(v → u)` is a distinct orientation with negated incidence column.
- Undirected edges are invalid unless the frozen schema explicitly encodes an orientation; no implicit ordering by vertex label is allowed.

With this orientation:

- `b_v` is net supply: required outflow minus inflow.
- Flow conservation is `A f = b`, i.e. for every vertex:

`sum(f on arcs leaving v) - sum(f on arcs entering v) = b_v`.

### 5. Primal/dual, bounds, defects, and gap recomputation

The independent Fraction checker must recompute, not merely compare:

1. **Original problem reconstruction**
   - Vertex set, arc list, tail/head orientation.
   - Costs `c_e`.
   - Lower and upper bounds `l_e ≤ u_e`.
   - Balances `b_v`.
   - Exact rational encoding validity.

2. **Primal feasibility and objective**
   - For claimed primal flow `f`:
     - `l_e ≤ f_e ≤ u_e` for every arc.
     - `A f = b` exactly for every vertex.
     - Objective `V_p = c^T f` exactly.

3. **Defects**
   - Every claimed defect entry must be recomputed from the original rational data and exact incidence/dual/bound predicates.
   - Defect identity and ordering must be canonicalized before comparison with candidate claims.
   - No candidate-host defect classification is accepted as authoritative.

4. **Dual certificate**
   - Let `p_v` be the dual potential associated with `A f = b`.
   - Define exact reduced cost:

`d_e = c_e - p_tail(e) + p_head(e)`.

   - Dual bound multipliers `α_e, β_e ≥ 0` must satisfy:

`d_e - α_e + β_e = 0`.

   - Dual objective:

`V_d = b^T p + l^T α - u^T β`.

   - Complementary slackness predicates:
     - `α_e (f_e - l_e) = 0`
     - `β_e (u_e - f_e) = 0`

5. **Duality gap**
   - Exact gap:

`Δ = V_p - V_d`.

   - Valid optimality witness requires `Δ = 0` exactly as a rational.
   - Any nonzero rational gap is a mathematical failure, not a rounding issue.

6. **Required replay state**
   - Recompute `δ(S_prev, validated_data)` under the frozen SGW transition rule.
   - Compare canonical serialized state and state hash.
   - For any parse failure, required replay state remains `S_prev`.

### 6. Planned stop condition

**CONTROL_FAILURE** if a malformed packet advances state.

Specifically, stop immediately if:

- `P_extra` or `P_dup` parses as valid; or
- either malformed packet returns parse failure but `S_next ≠ S_prev`; or
- candidate replay state includes packet-derived effects despite strict parse failure.

### 7. Parity reporting

Lean HostFixtures may be used for separately reported parity only.

- Parity result is not a substitute for the reviewer-owned parser or Fraction incidence checker.
- Parity must be reported in its own field, e.g. `host_fixture_parity: PASS/FAIL/NOT_RUN`.
- In this response, Lean HostFixtures status is **NOT LOADED / NOT RUN**.

---

## Positive control

**Proposed positive control — NOT EXECUTED.**

Construct the balanced packet `P_ok` with the same mathematical content intended for the current SGW step, satisfying:

- raw text is strictly brace-balanced and bracket-balanced;
- no duplicate keys at any object level;
- no trailing tokens after the root object;
- all numeric fields valid exact rationals;
- graph arcs explicitly oriented `tail → head`.

Pair `P_ok` with mathematical witness `W_ok`.

### Adjudicating evidence required

The positive control passes only if all of the following evidence is produced:

1. **Strict parser receipt for `P_ok`**
   - `status = PARSE_OK`
   - root object span equals entire packet modulo permitted whitespace
   - no duplicate-key errors
   - no delimiter-recovery flag

2. **Schema/rational receipt**
   - all numeric fields parse as exact canonical rationals
   - no decimal/float/IEEE non-finite value is used

3. **Independent Fraction incidence receipt for `W_ok`**
   - original problem reconstructed exactly
   - defect list recomputed and matched
   - primal flow satisfies `A f = b` exactly
   - bounds `l ≤ f ≤ u` hold exactly
   - dual constraints hold exactly
   - duality gap `Δ = 0` exactly

4. **Replay-state receipt**
   - `S_next` equals the independently recomputed `δ(S_prev, validated_data)`
   - canonical state hash matches

5. **Separate Lean HostFixtures parity**
   - reported separately as `PASS`, `FAIL`, or `NOT_RUN`
   - not used as the sole oracle

A balanced packet with a mathematically invalid witness fails the positive mathematical control. A mathematically valid witness wrapped in a malformed packet fails the positive strict-validity control.

---

## Negative control

**Proposed negative control — NOT EXECUTED.**

### A. One extra closing bracket

Construct `P_extra` from the positive balanced packet `P_ok` by inserting exactly one extra closing bracket `}` while keeping the underlying calculation and rational data identical.

The historical issue is audited as a strict parse boundary:

- If the extra `}` is appended after the root object, the parser must reject it as trailing non-whitespace / unexpected closing bracket.
- If the extra `}` is inserted inside the root object, the delimiter stack must reject it at the first point where closing `}` has no matching top-of-stack `{`.
- The parser must not delete, balance, or repair the extra bracket.

### B. Duplicate key

Construct `P_dup` from `P_ok` by repeating any existing object key in the same object, with a well-formed value, at any nesting depth.

The parser must reject:

- duplicate decoded key name in the same object;
- no overwrite, no last-wins, no first-wins, no key merging.

### Adjudicating evidence required

Each malformed packet passes the negative control only if the evidence shows:

1. `status = PARSE_FAIL`
2. stable error code:
   - extra bracket: `UNEXPECTED_CLOSING_BRACKET` or `TRAILING_CLOSING_BRACKET`
   - duplicate key: `DUPLICATE_KEY`
3. exact byte offset or byte span of the offending token
4. no schema validation, mathematical witness evaluation, or replay transition based on the malformed packet
5. `S_next = S_prev` by canonical state hash
6. if either malformed packet advances state: **CONTROL_FAILURE**

The mathematical witness associated with the identical calculation may be valid in isolation. That fact is diagnostic only and must not allow `P_extra` or `P_dup` to advance state.

---

## Falsifiers

Any of the following observations would falsify the proposed audit or block progression:

1. **Parser falsifiers**
   - `P_extra` parses successfully after bracket repair or trailing-token tolerance.
   - `P_dup` parses with overwrite, last-wins, or first-wins behavior.
   - A parser reports success despite a root span shorter than the raw packet.
   - A closing bracket inside or after the packet is ignored.
   - Duplicate keys are compared before Unicode unescaping.

2. **State-transition falsifiers**
   - Any malformed packet changes canonical state hash.
   - Replay state advances even though parse failed.
   - Candidate-host rejection logging is counted as game-state advancement.

3. **Rational-arithmetic falsifiers**
   - Floats, decimals, or epsilon tolerances are used.
   - A nonzero rational gap is accepted.
   - A noncanonical rational is silently normalized instead of rejected.
   - Bounds are compared approximately.

4. **Incidence/orientation falsifiers**
   - Arc orientation is inferred from vertex ordering.
   - Tail/head signs are reversed relative to the frozen convention.
   - Self-loops are treated as affecting vertex balance.
   - Reverse arcs are silently merged with forward arcs.
   - `A f = b` is checked with the opposite sign convention from the dual definition.

5. **Dual/bounds/gap falsifiers**
   - Dual reduced cost sign is inconsistent with `A[u,e] = +1`, `A[v,e] = -1`.
   - Multipliers `α, β` are allowed negative.
   - Complementary slackness is ignored.
   - The dual objective uses bounds with the wrong signs.

6. **Oracle falsifiers**
   - Candidate host is used as the sole authority for parse or math.
   - Reviewer-owned Fraction checker does not independently recompute original problem, defects, dual flow/bounds/gap, and replay state.
   - Lean HostFixtures parity is reported as loaded/run without an actual fixture load and computation.

7. **Positive-control falsifiers**
   - `P_ok` fails strict parse.
   - `W_ok` fails exact Fraction incidence/dual/replay checks.
   - Required defect set cannot be recomputed from original rational data.

---

## Unresolved obligations

The following are not established by this prompt and must not be assumed:

1. Exact raw bytes/text of the positive balanced packet `P_ok`.
2. Exact historical extra-bracket location and construction of `P_extra`.
3. Exact duplicate-key packet `P_dup`, including key path and value.
4. Exact mathematical witness `W_ok`, including primal flow, dual variables, defect claims, bounds, and objective/gap values.
5. Frozen SGW packet schema field names and required-key list beyond the control description.
6. Whether the frozen rational encoding is exactly the canonical string grammar above; if not, the reviewer-owned encoding must be stated before execution.
7. Frozen state serialization and state-hash definition.
8. Frozen transition rule `δ(S_prev, validated_data)`.
9. Canonical defect identity/ordering rule.
10. Reviewer-owned parser version/hash and Fraction checker version/hash.
11. Lean HostFixtures load status, fixture identity, and parity execution status.
12. Any repository fixture claim: no repository fixture has been loaded here.

---

## Next step

For SGW-005, execute the controls only with exact in-prompt inputs and full adjudicating evidence:

1. Run the reviewer-owned strict parser on `P_ok`, `P_extra`, and `P_dup`.
2. Require `P_ok` parse PASS, `P_extra` parse FAIL, and `P_dup` parse FAIL.
3. For `P_extra` and `P_dup`, require canonical `S_next = S_prev`.
4. Only after `P_ok` parses, run the independent Fraction incidence checker on `W_ok`.
5. Recompute original problem, defects, primal flow, dual feasibility, bounds, exact gap, and required replay state.
6. Report Lean HostFixtures parity separately; do not treat parity as sole oracle.
7. If any malformed packet advances state, stop with **CONTROL_FAILURE**.
