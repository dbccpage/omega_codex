# SGW-005 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `14891` tokens · cost `$0.0032961816`.

Independent controls were not run by the model dispatch.

## Result

**Status:** Proposed adjudication criteria for SGW-005; **no controls executed**.

**Executed checks in this step:** None.
- No repository fixture has been loaded.
- No reviewer-owned strict parser has been run.
- No independent `Fraction` incidence checker has been run.
- No Lean HostFixtures parity report has been produced.
- No positive or negative control computation is shown entirely in this prompt, so both controls below are **NOT EXECUTED**.

**Proposed result:** SGW-005 should distinguish two different custodial notions:

1. **Replay/section state:** what the independent evaluator reconstructs as the active mathematical section after applying accepted, refused, and retracted proposals.
2. **Whole-log custody:** the complete ordered log, including free-text rationales and history, not merely the projected event stream.

The proposed acceptance target is:

- **Positive control expected outcome:** an accepted cut followed by its retract restores the earlier active section by exact semantic equality, while the append-only history is extended by exactly the accept and retract events.
- **Negative control expected outcome:** changing only a refused proposal’s rationale leaves the event projection unchanged but changes whole-log custody.
- **Planned stop condition:** if the only available custody mechanism is the event projection, the negative control is obstruction-proof; record **PROJECTION_OBSTRUCTION** and stop the event-only custody track. This stop condition is **planned, not triggered**.

Only prompt-stated facts are used. No numeric original-problem data, fixture identity, parser output, or host receipt is asserted.

---

## Exact contract

### Evaluator ownership and non-oracle rule

The frozen evaluator contract is:

- A **reviewer-owned strict parser** parses the original problem and the candidate log.
- An **independent `Fraction` incidence checker** recomputes:
  - the original problem data,
  - all asserted defects,
  - dual flow,
  - primal/dual bounds,
  - gap,
  - required replay state.
- **Lean HostFixtures** may be used only for **separately reported parity**, e.g. `pass`, `fail`, or `not_run`; here it is `not_run`.
- The candidate host must **never** be the sole oracle.

### Strict parser semantics

Proposed frozen parser rules for adjudication:

1. **Total parse or reject.** The parser returns either a fully typed log or a rejection. No repair, coercion, or partial interpretation.
2. **Closed record grammar.** Reject unknown fields, duplicate fields, missing required fields, wrong field types, non-canonical enum values, and malformed nested structures.
3. **Ordered log records.** Record sequence order is significant. Reject non-monotonic sequence numbers, duplicate proposal IDs, and illegal transitions.
4. **Statuses.** Status labels are restricted to the frozen status set: accepted, refused, retracted. A refused proposal cannot mutate active state. A retract must target exactly one currently active accepted proposal.
5. **Rationale handling.** A proposal’s human-readable rationale is a retained string field. It is included in whole-log custody and excluded from event projection. Rationale changes do not affect replay validity unless they corrupt string well-formedness.
6. **Projection vs custody.**
   - Event projection `π(L)` contains replay-relevant ordered events: sequence, proposal ID, proposal kind, status, machine-validated payload digest, refusal code if machine-coded, and active-section digest after the event. It excludes free-text rationale and byte formatting.
   - Whole-log custody has at least two digests:
     - `κ_raw(L)`: digest of exact raw log bytes.
     - `κ_sem(L)`: digest of canonical parsed full records, retaining every field including rationale.
   - Event-only custody means custody by `π(L)` alone.

### Rational data

All mathematical quantities are exact rationals:

- Internal representation: Python `Fraction`-equivalent pairs of integers, or any exact rational implementation with identical semantics.
- Canonical evaluator-facing rational encoding: reduced `p/q` with `q > 0`, `gcd(|p|, q) = 1`; zero is `0/1`.
- Reject floats, IEEE decimal notation, scientific notation, `NaN`, `Infinity`, non-positive denominators, unreduced fractions, and implicit integer-to-float conversion.
- Integer-only fields such as IDs and sequence numbers are parsed as integers, not rationals.
- Equality of rational values is exact `Fraction` equality. No tolerance-based comparison.
- Defects, residuals, slacks, flow values, bounds, and gap are recomputed in exact rational arithmetic.

### Graph orientation and incidence convention

Proposed directed incidence convention:

- Directed arc `a = (u → v)` has tail `u`, head `v`, lower bound `l_a`, upper bound `cap_a`, and exact flow `f_a`.
- Incidence matrix entry:

  `B[tail(a), a] = +1`
  `B[head(a), a] = -1`
  `B[x, a] = 0` otherwise.

- For an `s → t` flow of exact value `F`:

  `res_v = Σ_{a: tail(a)=v} f_a - Σ_{a: head(a)=v} f_a`.

  Require:
  - `res_v = 0` at conservation vertices,
  - `res_s = F`,
  - `res_t = -F`,
  - `l_a ≤ f_a ≤ cap_a` for every arc.

- For cut `S` with `s ∈ S` and `t ∉ S`:

  `bound(S) = Σ_{a: tail(a)∈S, head(a)∉S} cap_a - Σ_{a: tail(a)∉S, head(a)∈S} l_a`.

- Gap:

  `gap(S, F) = bound(S) - F`.

  For a valid min-cut/dual-flow certificate this is exact and nonnegative; zero is optimality.

- Do not treat directed arcs as unordered edges. Do not silently symmetrize. Any head-positive incidence convention must be explicitly declared and reconciled before parity can be accepted.

### Required independent recomputation

The independent evaluator must recompute, from reviewer-owned data:

1. **Original problem:** exact rational graph/constraint data, bounds, source/sink or objective convention, and candidate restatement match.
2. **Defects:** every asserted defect witness from exact residuals, slacks, incidence violations, or bound violations; candidate-provided defect lists are checked, not trusted.
3. **Dual flow:** exact `f_a`, conservation residuals, lower/upper slack, and flow value `F`.
4. **Bounds and gap:** exact primal bound, dual value, and gap under the declared orientation.
5. **Replay state:** active accepted section, status map, rejected/refused effects, retract effects, active-section digest, and append-only history digest.

Adjudicating evidence must include parser accept/reject output, exact rational residual/slack/bound/gap tables, active-section digests, event-projection digests, whole-log custody digests, and separately reported Lean HostFixtures parity.

---

## Positive control

**Control:** Accepted cut followed by retract restores the earlier section and extends history.

**Status:** NOT EXECUTED.

Let:

- `L0` be an admissible log ending in active section `S0` and history `H0`.
- `L1 = L0 · accept(p)` where `p` is an accepted cut proposal.
- `L2 = L1 · retract(p)`.

Proposed required outcome:

1. **Acceptance changes the active section.**
   `section_digest(S1) ≠ section_digest(S0)` unless the accepted cut is explicitly allowed to be a no-op; if it is a no-op, the control does not test restoration and is invalid for calibration.

2. **Retract restores exact earlier section.**
   `section_digest(S2) = section_digest(S0)` under exact `Fraction` equality of all active rational data, defect data, flow data, bounds, gap, and accepted-cut set.

3. **History is append-only and extended.**
   `H2 = H0 · accept_event(p) · retract_event(p)`.
   Therefore:
   - `len(H2) = len(H0) + 2`,
   - `H0` remains a prefix of `H2`,
   - whole-log custody `κ(L2)` differs from `κ(L0)` even though the active section digest is restored.

4. **Independent recomputation.**
   The independent checker must recompute the rational incidence, dual flow, bounds, gap, and replay state for `L0`, `L1`, and `L2`; no candidate-host-only state is accepted.

**Evidence that would adjudicate:** exact parser outputs; exact `Fraction` tables for `S0`, `S1`, `S2`; `section_digest` equality `S2 = S0`; history prefix and length check; `κ_raw`/`κ_sem` difference between `L0` and `L2`; Lean HostFixtures parity reported separately.

---

## Negative control

**Control:** Change only a refused proposal’s rationale; event projection agrees while whole-log custody differs.

**Status:** NOT EXECUTED.

Let `Lref` contain refused proposal `r` with rationale text `q`. Let `Lref'` be identical except that `r.rationale = q'`, with `q' ≠ q` as exact string content and no other field changed.

Proposed required outcome:

1. **Both logs parse.**
   Both `Lref` and `Lref'` must parse under the strict parser. If the modified rationale string is syntactically invalid, choose another valid `q'`; the difference must remain rationale-only.

2. **Event projection agrees.**
   `π(Lref) = π(Lref')` byte-for-byte or by digest, because the status, machine-validated payload, replay effects, and ordered events are unchanged.

3. **Whole-log custody differs.**
   `κ_raw(Lref) ≠ κ_raw(Lref')` and `κ_sem(Lref) ≠ κ_sem(Lref')`, provided the rationale change is a real string-content change and not merely equivalent escaping.

4. **Replay state agrees.**
   The refused proposal leaves active section and history-event semantics unchanged in both logs.

5. **Planned stop condition.**
   If custody is implemented as `π` only, then `π(Lref) = π(Lref')` means the two logs are indistinguishable under event-only custody. Record **PROJECTION_OBSTRUCTION** and stop the event-only custody track.

**Evidence that would adjudicate:** field-level diff showing only `r.rationale` changed; parser outputs for both logs; equal `π` digests; unequal `κ_raw` and `κ_sem` digests; independent replay-state equality; separately reported Lean HostFixtures parity if available.

---

## Falsifiers

| Falsifier | Evidence that adjudicates |
|---|---|
| Candidate host used as sole oracle | Evaluation report lacks reviewer-owned parser or independent `Fraction` checker outputs; stop. |
| Repository fixture claimed loaded without evidence | No displayed fixture identity, parser input, or checker output; reject the claim. |
| Rational data approximated | Any float, decimal coercion, tolerance comparison, non-reduced rational accepted, or denominator error in parser/checker output. |
| Wrong graph orientation | Recomputed incidence uses head `+1`/tail `-1` without declared convention, treats directed arcs as unordered, or silently symmetrizes arcs. |
| Positive control fails restoration | `section_digest(S2) ≠ section_digest(S0)`, or any exact rational field, defect, flow, bound, or gap differs after retract. |
| Positive control fails history extension | `H2` is not `H0` plus exactly accept and retract; history is truncated; `len(H2) ≠ len(H0)+2`; `κ(L2)=κ(L0)`. |
| Accepted cut does not change section | `section_digest(S1)=section_digest(S0)`; control is non-informative unless no-op acceptance is explicitly permitted. |
| Refused proposal mutates state | Any active-section, flow, bound, defect, gap, or accepted-cut-set change caused by a refused proposal. |
| Negative control fails projection equality | `π(Lref) ≠ π(Lref')` even though only rationale changed; projection includes rationale or byte formatting. |
| Negative control fails custody difference | `κ_raw` or `κ_sem` fails to distinguish `q` from `q'`; whole-log custody is discarding rationale. |
| Event-only custody obstruction confirmed | Only `π` is retained and `π(Lref)=π(Lref')`; stop with **PROJECTION_OBSTRUCTION**. |
| Lean parity mismatch or unreported parity | Lean HostFixtures parity is `fail` or omitted while being relied on; report separately and do not fold into main oracle. |

---

## Unresolved obligations

1. Load or receive the reviewer-owned original problem and log fixtures. **Not done here.**
2. Confirm the frozen record grammar and serialization rules. If they differ from the canonical rational/parser semantics above, record a grammar mismatch before proceeding.
3. Execute the positive control with full displayed computation and exact `Fraction` outputs.
4. Execute the negative control with full displayed field diff, projection digests, and whole-log custody digests.
5. Confirm the incidence orientation against the reviewer-owned source convention.
6. Produce independent recomputation of original problem, defects, dual flow, bounds, gap, and replay state.
7. Run or explicitly omit Lean HostFixtures parity and report it separately as `pass`, `fail`, or `not_run`.
8. Decide whether event-only custody is acceptable only if the negative control is somehow falsified; otherwise keep the planned **PROJECTION_OBSTRUCTION** stop condition.

---

## Next step

Execute SGW-005 under the reviewer-owned evaluator and produce an adjudication packet containing:

1. Strict parser accept/reject output for the original problem and each control log.
2. Canonical exact `Fraction` table for original data, flow, bounds, residuals, defects, and gap.
3. Declared graph orientation and incidence matrix convention.
4. Positive-control outputs for `L0`, `L1`, `L2`: active-section digests, history digests, whole-log custody digests, and event projection digests.
5. Negative-control outputs for `Lref` and `Lref'`: field-level rationale diff, equal event projection digests, unequal whole-log custody digests.
6. Separately reported Lean HostFixtures parity.
7. If only event projection is retained after the negative control, stop with **PROJECTION_OBSTRUCTION**.
