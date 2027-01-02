# SGW-001 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `14097` tokens · cost `$0.0031181968`.

Independent controls were not run by the model dispatch.

## Result

**Proposed result — G0 freeze by source-reference, not by invented literals.**

Freeze the original graph demand as the reviewer-owned original problem source \(P_0\) and its original edge table \(E_0\). The literal edge table, shipped path fixture, rational labels, source/sink/demand data, and exact Section/Dual field names are **not present in this prompt**, so I do **not** assert their contents, hashes, or fixture identity. Any later substitution of \(E_0\), required evidence, orientation, rational encoding, answer shape, or verdict vocabulary is `DEMAND_DRIFT`.

Proposed immutable G0 objects:

1. **Original demand \(D_0\)**: the original problem’s graph demand and edge table \(E_0\), including every edge id, ordered endpoint pair, rational label/capacity/cost/weight, and objective direction as stated in \(P_0\).
2. **Rational carrier \(\mathbb{Q}_0\)**: exact arbitrary-precision rationals only, represented canonically as reduced `n/d` with `d > 0` and `gcd(|n|, d) = 1`; integers as `n/1`; zero as `0/1`; no floats, no tolerances, no rounding.
3. **Graph orientation**: proposed as directed tail-first ordered edges `(tail, head, rational_data)` with incidence convention `D[v,e] = +1` if `v = tail(e)`, `D[v,e] = -1` if `v = head(e)`, else `0`. Path traversal requires `head(e_i) = tail(e_{i+1})`; reversed traversal is invalid unless an explicit reverse edge exists in \(E_0\). If \(P_0\) declares undirected edges or a different incidence sign convention, this proposed freeze is falsified and must be corrected before acceptance.
4. **Section/Dual answer shape**: frozen to the reviewer-owned original schema. No candidate may add, omit, rename, or alias required Section or Dual fields. The parser must bind every edge claim to \(E_0\) and recompute defects, dual flow, bounds, and gap independently.
5. **Verdict vocabulary**: frozen to the tokens listed in **Exact contract** below.
6. **Independent evaluator**: reviewer-owned strict parser plus independent `Fraction` incidence checker. Lean HostFixtures parity is separately reported. The candidate host is never the sole oracle.

**Executed checks: none.** No repository fixture has been loaded; no Lean HostFixtures run has been executed; no edge equality, incidence residual, defect comparison, dual bound, gap, or control verdict has been computed in this prompt. Therefore both controls below are `CONTROL_NOT_EXECUTED`.

---

## Exact contract

### 1. Source of truth and drift rule

Let \(P_0\) be the reviewer-owned original problem source and \(E_0\) its original edge table. \(P_0\), \(E_0\), the shipped path fixture, and the required evidence schema are immutable for G0.

`DEMAND_DRIFT` is triggered if any of the following changes after the freeze:

- an edge id, endpoint, orientation, or rational datum in \(E_0\);
- the demand vector, source/sink, objective direction, or problem constraints;
- the shipped path fixture used by the positive control;
- the required Section/Dual evidence fields;
- the rational carrier or parser semantics;
- the verdict vocabulary.

A changed graph produced by an edge edit must be labeled \(E_\Delta\), never treated as \(E_0\).

### 2. Rational data

All numeric data in the original problem, candidate claims, defects, flow values, bounds, objective values, and gaps are exact `Fraction` values.

Canonical form:

- numerator and denominator are integers;
- denominator strictly positive;
- reduced by greatest common divisor;
- zero is `0/1`;
- equality is exact rational equality after canonicalization.

Reject:

- floating-point values;
- decimal or scientific notation unless explicitly included in the frozen \(P_0\) literal grammar and converted exactly to `Fraction`;
- division by zero;
- tolerance-based comparisons;
- rounding.

### 3. Parser semantics

The parser is reviewer-owned and strict.

Required behavior:

- exact, case-sensitive section and field names;
- exact edge-id matching against \(E_0\);
- duplicate keys or duplicate required fields are parse errors;
- unknown fields are rejected unless explicitly frozen in \(P_0\);
- missing required evidence is rejected;
- edge-list order and witness-path order are significant;
- defect sets, if represented as sets, are sorted by a deterministic canonical key such as `(edge_id, field, original_canonical_value, claimed_canonical_value)`;
- all parse failures return `PARSE_ERROR`, not a repaired interpretation.

The parser must produce canonical internal objects for:

- \(E_0\);
- candidate Section claims;
- candidate Dual certificate;
- candidate defect claims;
- candidate verdict token.

The candidate host never supplies the authoritative parse.

### 4. Graph orientation and incidence

Proposed orientation freeze:

- Every edge row in \(E_0\) is an ordered directed edge `e = (u, v, q, ...)` with tail `u`, head `v`, and exact rational data `q`.
- Reverse traversal of `e` is not allowed unless \(E_0\) explicitly contains `(v, u, ...)`.
- Incidence matrix \(D\):

\[
D[v,e] =
\begin{cases}
+1 & \text{if } v = \operatorname{tail}(e),\\
-1 & \text{if } v = \operatorname{head}(e),\\
0 & \text{otherwise.}
\end{cases}
\]

Thus \((D x)_v\) is net outflow minus net inflow for edge flow vector \(x\).

A path witness is valid only if, for every consecutive edge pair \((e_i, e_{i+1})\),

\[
\operatorname{head}(e_i) = \operatorname{tail}(e_{i+1}),
\]

and every edge id in the witness exists in \(E_0\) with matching ordered endpoints and rational data.

If \(P_0\) is undirected or uses opposite incidence signs, that is a falsifier of this proposed G0 orientation contract.

### 5. Section/Dual answer shape

The downstream answer shape is frozen to the reviewer-owned Section/Dual schema in \(P_0\). The parser must enforce it exactly.

Minimum evidentiary content that the independent evaluator must be able to recompute:

- **Section side**:
  - edge claims bound to \(E_0\);
  - witness path or section object, if required by \(P_0\);
  - defect list, recomputed independently from candidate claims versus \(E_0\).
- **Dual side**:
  - exact rational flow/certificate values on edges or dual variables as required by \(P_0\);
  - lower and upper bound verification;
  - primal/objective value and dual bound;
  - exact gap.
- **Verdict field**:
  - one token from the frozen vocabulary.

No candidate-supplied defect list, flow, bound, or gap is accepted unless it matches independent recomputation.

### 6. Independent Fraction incidence checker recomputations

For every replay, the independent checker must recompute from \(P_0\) and \(E_0\):

1. original graph demand \(D_0\), edge table \(E_0\), vertices, objective direction, and constraints;
2. canonical encoding and digest of \(E_0\), once the reviewer-owned source is supplied;
3. every candidate edge claim versus \(E_0\);
4. the full defect set by exact rational and endpoint comparison;
5. path or section validity under the frozen orientation;
6. dual flow feasibility via exact `Fraction` incidence arithmetic, including \(D x = b\) or the constraint form frozen in \(P_0\);
7. lower/upper bound satisfaction for all constrained variables;
8. dual bound validity;
9. primal/dual gap using exact rationals:
   - for minimization: `gap = primal_value - dual_bound`;
   - for maximization: `gap = dual_bound - primal_value`;
   - no tolerance is allowed;
10. required replay state, including parser version/grammar id, checker version, canonical \(E_0\) digest, candidate digest, recomputed defects, flow, bounds, gap, control statuses, and separately reported Lean HostFixtures parity status.

Lean HostFixtures parity must be reported separately as `PARITY_MATCH`, `PARITY_MISMATCH`, or `PARITY_NOT_RUN`. It does not replace the independent `Fraction` checker. The candidate host is never the sole oracle.

### 7. Frozen verdict vocabulary

Top-level step verdicts:

- `FROZEN_PROPOSED`
- `FROZEN_ACCEPTED`
- `HOLD_FOR_EVIDENCE`
- `DEMAND_DRIFT`

Control verdicts:

- `CONTROL_PASS`
- `CONTROL_FAIL`
- `CONTROL_NOT_EXECUTED`

Evaluator diagnostics:

- `VALID`
- `INVALID`
- `PARSE_ERROR`
- `INCIDENCE_ERROR`
- `BOUND_ERROR`
- `GAP_ERROR`

Lean parity statuses:

- `PARITY_MATCH`
- `PARITY_MISMATCH`
- `PARITY_NOT_RUN`

No free-form machine verdict token is accepted.

---

## Positive control

**Statement:** A witness on the shipped path fixture matches every edge.

**Status:** `CONTROL_NOT_EXECUTED`.

No fixture has been loaded and no per-edge computation is shown in this prompt.

**Proposed control design:**

Use the reviewer-owned shipped path fixture \(W_{\text{fix}}\) for \(E_0\). The independent checker should display enough evidence to adjudicate:

1. fixture identity and canonical edge sequence;
2. for every listed edge \(e_i\) in \(W_{\text{fix}}\):
   - edge id exists in \(E_0\);
   - tail matches \(E_0\) tail exactly;
   - head matches \(E_0\) head exactly;
   - rational data match by canonical `Fraction` equality;
3. path continuity: \(\operatorname{head}(e_i) = \operatorname{tail}(e_{i+1})\) for every adjacent pair;
4. endpoint/demand satisfaction required by \(P_0\);
5. incidence residual under \(D x = b\), if the witness induces a flow vector;
6. separate Lean HostFixtures parity status, if executed.

**Adjudication:**

- `CONTROL_PASS` iff every per-edge equality is true, continuity holds, and demand/incidence checks required by \(P_0\) pass exactly.
- `CONTROL_FAIL` if any edge claim differs, any rational comparison fails, any continuity condition fails, or any required incidence/demand check fails.
- If the shipped fixture itself differs from the frozen fixture, report `DEMAND_DRIFT`.

---

## Negative control

**Statement:** A candidate edits an edge claim and would solve the changed problem.

**Status:** `CONTROL_NOT_EXECUTED`.

No candidate edit, changed edge table, or dual-run computation is shown in this prompt.

**Proposed control design:**

Construct an explicit single-edge edit \(\Delta\) from \(E_0\) to \(E_\Delta\), for example changing one edge id’s ordered endpoint pair or rational datum. Then evaluate the edited candidate claim under two distinct graphs:

1. Against frozen \(E_0\):
   - independent parser/checker must reject or report a defect on the edited edge;
   - it must not solve \(E_0\) unless the edit was actually present in \(E_0\).
2. Against \(E_\Delta\):
   - independent parser/checker may accept, showing that the edited claim solves the changed problem.
3. Replay state must label the second run explicitly as \(E_\Delta\), not \(E_0\).

**Evidence that would adjudicate:**

- canonical diff \(E_0 \to E_\Delta\);
- independent checker report on \(E_0\) with exact defect on the edited edge;
- independent checker report on \(E_\Delta\) showing validity for the changed problem;
- exact rational flow/bounds/gap recomputation for the changed run;
- separate Lean HostFixtures parity status, if executed;
- explicit confirmation that the candidate host was not the sole oracle.

**Adjudication:**

- `CONTROL_PASS` iff the edited claim is rejected on \(E_0\) and accepted on \(E_\Delta\) under independent exact checking.
- `CONTROL_FAIL` if the edited claim is accepted as solving \(E_0\), or if \(E_\Delta\) is conflated with \(E_0\).

---

## Falsifiers

| Falsifier | What would adjudicate it |
|---|---|
| \(E_0\) is not actually frozen, or its edge table changes between steps | Reviewer-owned canonical source snapshots/digests of \(E_0\); any mismatch triggers `DEMAND_DRIFT` |
| Required evidence changes: Section/Dual fields, fixture, parser grammar, verdict vocabulary, or replay state | Frozen schema and parser grammar id versus later artifact; any change triggers `DEMAND_DRIFT` |
| Original graph is undirected, or incidence sign convention differs from the proposed directed tail-first convention | \(P_0\) orientation statement; incidence matrix convention; path adjacency rules |
| Rational data are handled as floats or with tolerance | Parser tokenization, canonical `Fraction` outputs, exact equality reports; any float/tolerance use invalidates checker |
| Candidate edge claims are accepted without exact comparison to \(E_0\) | Independent recomputed defect set versus candidate defect set; exact per-edge equality evidence |
| Path witness uses reversed or nonexistent edges | Per-edge ordered endpoint lookup in \(E_0\); continuity check `head(e_i)=tail(e_{i+1})` |
| Dual flow is accepted without incidence verification | Independent `D x = b` residual and exact bound inequality reports |
| Dual bounds or gap are not recomputed exactly | Independent rational objective value, dual bound, and gap calculation; any mismatch is `BOUND_ERROR` or `GAP_ERROR` |
| Positive control fails to match every fixture edge | Complete per-edge fixture comparison; any mismatch is `CONTROL_FAIL` or fixture drift |
| Negative control accepts an edited edge as solving \(E_0\) | Two-run independent checker evidence on \(E_0\) and \(E_\Delta\); acceptance on \(E_0\) falsifies soundness |
| Candidate host is used as sole oracle | Absence of reviewer-owned parser/checker evidence; contract violation |
| Lean parity is used as primary result instead of separate parity report | Any replay where Lean HostFixtures determines validity in place of the independent `Fraction` checker |
| Verdict outside frozen vocabulary appears in machine replay | Strict parser output `PARSE_ERROR` |
| Replay state omits required fields | Independent replay-state completeness check; omission is `INVALID` or `HOLD_FOR_EVIDENCE` |

---

## Unresolved obligations

1. Supply or bind the reviewer-owned original source \(P_0\) and literal edge table \(E_0\).
2. Supply or bind the shipped path fixture \(W_{\text{fix}}\), including its canonical identity.
3. Confirm the graph orientation. The proposed contract above is directed tail-first; if \(P_0\) says otherwise, revise before acceptance.
4. Freeze the exact literal Section/Dual field names and order from \(P_0\). This response does not invent those literals.
5. Freeze the exact numeric literal grammar of \(P_0\), especially if decimals appear; all semantics remain exact `Fraction`.
6. Supply the reviewer-owned strict parser grammar/version and independent `Fraction` checker identity.
7. Supply the Lean HostFixtures identity/version for separately reported parity.
8. Execute the positive control with a complete displayed per-edge computation.
9. Execute the negative control with a complete displayed \(E_0 \to E_\Delta\) diff and two independent checker reports.
10. Produce required replay state only after the independent computations are actually shown.

Until these are resolved, G0 is `HOLD_FOR_EVIDENCE`, not `FROZEN_ACCEPTED`, and both controls remain `CONTROL_NOT_EXECUTED`.

---

## Next step

Before G1, the reviewer must either supply the canonical \(P_0\), \(E_0\), shipped path fixture, Section/Dual schema, parser grammar, checker identity, and Lean HostFixtures identity, or confirm that the by-reference freeze above is accepted with those artifacts attached.

Then execute and display:

1. positive control: shipped fixture witness versus every edge of \(E_0\);
2. negative control: edited claim rejected on \(E_0\) and accepted on explicitly labeled \(E_\Delta\);
3. independent `Fraction` recomputation of defects, dual flow, bounds, gap, and required replay state;
4. separate Lean HostFixtures parity report.

If the original edge table or any required evidence changes during this process, stop with `DEMAND_DRIFT`. Otherwise record `FROZEN_ACCEPTED` and proceed.
