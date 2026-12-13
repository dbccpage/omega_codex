# MUSE-IR-004 Checkpoint 2 — Finite Quotient: Input & Receipt Specification (v1)

AuthorityEffect: None. Pure Python stdlib, exact arithmetic, no floats anywhere
(float literals in JSON input/receipt are rejected at parse time).

## 1. Scope: finite system, not a sample

The input describes a **complete finite deterministic transition system**.
`kind` must be exactly `"finite_system"`. Any other kind — in particular a
finite *sample* / trace set of an infinite system (`"finite_sample"`, etc.) —
is **rejected**: samples cannot support the coarseness claim of §5, because an
unobserved state/transition could force a finer (or invalidate a coarser)
partition. There is no sampling mode in v1.

## 2. Input format (schema v1)

Top level: a JSON object with **exactly** these fields (missing or unknown
fields are rejected — unspecified semantics are never defaulted):

```json
{
  "schema_version": 1,
  "kind": "finite_system",
  "states": ["a", "b"],
  "readouts": {
    "obs": {"values": {"a": 0, "b": 1}, "equality": "exact_json_scalar"}
  },
  "operations": [
    {"name": "f", "applicability": "total",
     "transitions": {"a": "b", "b": "b"}, "refusal_semantics": "none_total"},
    {"name": "g", "applicability": "partial",
     "transitions": {"a": "a"},
     "refusal_semantics": "missing_transition_is_refusal"}
  ]
}
```

Rules (all enforced by both solver and checker, independently):

- `schema_version`: the integer `1` (booleans are not integers here).
- `states`: non-empty list of unique non-empty strings. **The empty carrier
  is rejected, not treated as vacuously true** — a quotient claim over no
  states would be content-free and its receipt indistinguishable from a
  truncated input. Duplicate states are rejected.
- `readouts`: non-empty object. Each readout has exactly `values` and
  `equality`.
  - `values` maps **exactly** the carrier states to JSON scalars
    (string / integer / boolean / null). A missing readout entry, an entry
    for a non-state, a float, an array, or an object value is rejected.
  - `equality` must be declared per readout and must be
    `"exact_json_scalar"`: two readout values agree iff they are the same
    JSON scalar (`1` ≠ `true` ≠ `"1"`). Any other or missing equality
    declaration is rejected; approximate/tolerance equality does not exist
    in v1 (it would need exact-rational semantics, not floats).
- `operations`: a list, possibly empty (an explicitly empty list is a
  specified system with no moves; the quotient is then the readout
  partition). Each operation has exactly `name`, `applicability`,
  `transitions`, `refusal_semantics`; names are unique non-empty strings.
  - `transitions` maps source states to target states; every source and
    target must lie in the carrier (transition to outside the carrier is
    rejected).
  - `applicability: "total"` requires a transition from **every** state and
    `refusal_semantics: "none_total"` (refusal never occurs).
  - `applicability: "partial"` requires
    `refusal_semantics: "missing_transition_is_refusal"` (see §3). A partial
    operation that happens to define every transition is allowed; refusal
    then simply never occurs extensionally.
  - Any other applicability/refusal-semantics pairing is rejected.
- Duplicate JSON object keys anywhere are rejected. Unknown operations can
  therefore only appear in a receipt witness, where the checker rejects them.

`schema_v1.json` is the same contract in JSON-Schema form for tooling; the
executable validators in `quotient.py` / `checker.py` are authoritative
(stdlib only — no `jsonschema` dependency), and they are stricter than the
schema where JSON Schema cannot express cross-field rules (carrier coverage,
uniqueness, totality).

## 3. Refusal / missing / empty-domain semantics

- **Refusal** is an observable outcome, distinct from every state and from
  every readout value. Applying a partial operation at a state with no
  declared transition **refuses**: the run stops there, and the endpoint is
  `{"outcome": "refusal", "refused_op": <op>, "at_step": <1-based step>}`.
  There is no "missing = stay", "missing = unknown", or nondeterministic
  reading; missing means refusal, and only because the input declared
  `missing_transition_is_refusal`.
- In signatures and in the image system, refusal is the token `null`
  (block transition `null` = every member state refuses that operation).
- **Empty domain**: a partial operation with `"transitions": {}` refuses at
  every state. That is a specified, meaningful operation (it distinguishes
  nothing by itself, since all states refuse it identically) and is allowed.
  The empty *carrier*, by contrast, is rejected (§2).
- A distinguishing sequence stops at refusal: if one side refuses at step
  `k` and the other does not refuse at step `k`, the sequence distinguishes.
  Both sides refusing at the **same** step does not distinguish, and no
  continuation past a refusal is meaningful. A sequence whose refusal occurs
  before its last operation is never shortest (its prefix already
  distinguishes, or neither does), so the shortestness check rejects it.

## 4. Equivalence and the quotient claim

Two states are **equivalent** iff no finite operation sequence distinguishes
them, where a sequence distinguishes iff the observed endpoints differ:
exactly one side refuses during it, both refuse at different steps, or both
sides reach states whose readout vectors (all readouts, exact scalar equality)
differ. In the different-step case the earlier refusal already supplies a
shorter separating prefix. The empty sequence
distinguishes exactly when the readout vectors already differ.

The solver computes the partition into equivalence classes by partition
refinement: start from readout-signature blocks; repeatedly split each block
by the full signature `(readout vector, [(op, successor block | null) for op
in lexicographic order])` until stable.

## 5. Receipt format and what "coarsest" is checked to mean

A `SUCCESS` receipt contains exactly: `schema_version`, `kind`
(`"quotient_receipt"`), `status`, `input_digest`, `budget`, `work_used`,
`blocks`, `block_readouts`, `block_transitions`,
`distinguishing_witnesses`, `refinement_log`.

- `input_digest`: `"sha256:" + hex(sha256(canonical JSON of the input))`,
  canonical = `json.dumps(obj, sort_keys=True, separators=(",", ":"),
  ensure_ascii=False)` in UTF-8.
- `blocks`: canonical order (each block sorted lexicographically, the list
  of blocks sorted lexicographically), covering the carrier disjointly.
- `block_readouts[i]` / `block_transitions[i]`: the image readout vector and
  image transitions of block `i` (`null` = refusal). These must be
  *realized* by every member state (readout agreement + transition
  congruence), which the checker verifies state by state.
- `distinguishing_witnesses`: exactly one per pair of distinct blocks
  `i < j`, in pair order, using the lexicographically smallest
  representative of each block, with `sequence`, `endpoint_a`, `endpoint_b`
  as in §3. The sequence is claimed **shortest**, and **lexicographically
  smallest among shortest** under lexicographic operation order. (Because
  the partition is a congruence, a sequence distinguishing the
  representatives distinguishes any cross-block pair of states: members of a
  block share readout, refusal pattern, and successor blocks step by step.)
- `refinement_log`: one entry per iteration
  `{iteration, blocks_before, signatures, blocks_after}`, starting from the
  readout partition and ending with a stable iteration
  (`blocks_before == blocks_after == blocks`). It is replayable: the checker
  recomputes every signature and every split and requires an exact match.
- **Coarseness** is not taken on trust from the log. It is certified by the
  witnesses: stability (congruence + readout agreement) shows no block needs
  splitting, and a distinguishing witness for every pair of blocks shows no
  two blocks can be merged. Together: the partition is the coarsest stable
  partition, i.e. exactly the equivalence classes of §4. An over-refined
  partition necessarily has a block pair with no distinguishing sequence,
  so its witness check fails.

## 6. Budget

The budget is an **explicit, required** parameter (`quotient.py ... --budget
N`, positive integer work units; one unit per initial-signature computation,
per refinement signature computation, and per BFS pair expansion). If the
work exceeds the budget the solver emits a receipt with
`status: "BUDGET_EXHAUSTED"` (digest, budget, work used; **no** blocks or
witnesses, hence no quotient claim) and exits 3. The checker rejects any
non-`SUCCESS` receipt. The work counter is solver-reported metadata checked
for range, not an independently certified runtime bound. Budget exhaustion is never reported as success, and a
partial partition is never emitted.

## 7. Exit codes

- `quotient.py`: 0 success, 3 budget exhausted, 2 invalid input, 1 usage/IO.
- `checker.py`: 0 accepted, 2 rejected (JSON `{"status": "REJECTED",
  "reason": ...}` on stdout), 1 usage/IO. The checker reads only the input
  and receipt files and does not import the solver.
