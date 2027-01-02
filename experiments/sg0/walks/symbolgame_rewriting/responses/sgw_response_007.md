# SGW-007 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `17376` tokens · cost `$0.0038537968`.

Independent controls were not run by the model dispatch.

## Result

**Proposed result only; not executed.** Grounded solely in the Step SGW-007 prompt. No repository fixture has been loaded, no counts or pins are asserted, no sealed artifacts have been observed, and neither control has been executed.

I propose freezing the following **two hidden rosters at family level** for Generation G0, conditional on independent custodian recomputation from raw evidence:

1. **`R_G_SHIFT_G0` — shifted graph roster**
   - Hidden live roster of graph-family instances.
   - Family-level descriptor: directed ordered graph tasks produced by a declared family-level shift/relabeling/order transformation, with exact rational weights wherever weights appear.
   - Must exclude training graphs, build-split relatives, and solution-bearing dependencies.

2. **`R_XDOM_DEMAND_G0` — cross-domain new demand-contract roster**
   - Hidden live roster of non-graph demand-contract instances.
   - Family-level descriptor: newly authored demand/capacity/cost-style contract tasks with exact rational quantitative data, cross-domain relative to the graph roster.
   - Must exclude build-split relatives, solution-bearing dependencies, and any overlap with the shifted graph roster.

**Executed checks:** None.
**Control status:** Both controls below are `SPECIFIED_NOT_EXECUTED`. No computation is shown entirely in this prompt; therefore no control is executed.
**Decision status now:** `EVIDENCE_INSUFFICIENT` / freeze not effective until the independent custodian recomputes count, pins, schema, controls, and decision from raw evidence.

---

## Exact contract

### 1. Custodian recomputation scope

The independent custodian must recompute all of the following from raw evidence and the fixed decision table, not from summaries or assertions in this response:

- **Count:** number of validated items in each hidden roster and each control stream; duplicate item pins are invalid.
- **Pins:** item pins and family pins from canonical raw records.
- **Schema:** validity of task records, control manifests, provenance/dependency records, and response records.
- **Controls:** positive-control cleanliness and negative-control detectability.
- **Decision:** one final decision from the fixed decision table below.
- **Costs, when reported:** complete serialized byte lengths with nonresponses retained in denominators.

No model, builder, or generator may access holdout raw records, answer keys, seeds, or sealed pins before the freeze receipt is issued.

### 2. Family-level roster definitions

#### `R_G_SHIFT_G0`

A valid item in `R_G_SHIFT_G0` must satisfy:

- `roster_id = "R_G_SHIFT_G0"`, `generation = "G0"`, `step = "SGW-007"`.
- `orientation = "directed_ordered"`.
- Graph object contains canonical vertex identifiers and ordered edges `(from, to, weight?)`, where `from -> to` is directed.
- Edge order in storage is not semantically significant; canonical pin computation sorts edges.
- Any weight or other rational quantity obeys the rational-data contract below.
- Item has a `shift_certificate_ref` in raw evidence sufficient for the custodian to recompute that it belongs to the declared shifted graph family.
- Item has no forbidden overlap with any training graph under directed weighted isomorphism, no build-split lineage relation, and no solution-bearing dependency.

#### `R_XDOM_DEMAND_G0`

A valid item in `R_XDOM_DEMAND_G0` must satisfy:

- `roster_id = "R_XDOM_DEMAND_G0"`, `generation = "G0"`, `step = "SGW-007"`.
- Domain is non-graph demand contracts.
- Quantitative fields such as demand, capacity, cost, penalty, inventory, or threshold values are exact rationals under the rational-data contract.
- Item is not merely a graph task re-encoded as a contract.
- Item has provenance establishing that it is new relative to training/build artifacts and disjoint from `R_G_SHIFT_G0`.
- Item has no build-split relative and no solution-bearing dependency.

Only these family-level descriptors are proposed here. Actual item IDs, raw values, seeds, counts, and pins remain hidden from this step and must be recomputed privately by the custodian.

### 3. Canonicalization and pins

Let `canon(x)` be deterministic UTF-8 JSON serialization with:

- object keys sorted lexicographically by Unicode code point;
- no insignificant whitespace;
- no Unicode normalization;
- arrays in declared schema order;
- graph edges sorted by canonical tuple `(from, to, canonical_weight_or_null)`;
- integer fields in base-10 without leading zeros;
- rational fields represented only by the canonical rational strings specified below.

For each validated task record `T`:

```text
item_pin(T) =
  SHA-256(
    UTF8(
      "SGW-007\0G0\0ITEM\0" ||
      roster_id(T) || "\0" ||
      canon(T)
    )
  )
```

For each roster `R`:

```text
family_pin(R) =
  SHA-256(
    UTF8(
      "SGW-007\0G0\0FAMILY\0" ||
      roster_id(R) || "\0" ||
      sorted_hex_join("\n", { item_pin(T) : T in R })
    )
  )
```

The custodian must recompute these pins from raw evidence. This response asserts no numeric pin values.

### 4. Rational-data semantics

Rational quantities must be exact, never IEEE floating point approximations.

A rational field must be a JSON string matching:

```text
^-?(0|[1-9][0-9]*)/(0|[1-9][0-9]*)$
```

with:

- denominator strictly positive;
- `gcd(abs(numerator), denominator) = 1`;
- zero represented only as `"0/1"`;
- integers represented as `"n/1"` if typed rational;
- negative sign only in the numerator.

Reject for rational fields:

- JSON number tokens;
- decimals;
- scientific notation;
- `NaN`, `Infinity`;
- unreduced fractions;
- denominator zero;
- noncanonical zero forms such as `"0/5"` or `"-0/1"`.

Equality and comparison of rational values must be performed with arbitrary-precision integer arithmetic on canonical numerator/denominator pairs.

### 5. Parser semantics

Parsing is strict and deterministic:

- Encoding must be valid UTF-8 without BOM.
- JSON must conform to RFC 8259 with no comments, trailing commas, duplicate object keys, `NaN`, or `Infinity`.
- Object key order is ignored semantically after duplicate-key rejection.
- Arrays are ordered unless the schema explicitly declares a set.
- Strings are compared by exact Unicode scalar sequence; no Unicode normalization is applied.
- Parse failure, schema failure, missing required field, or wrong task identifier is a nonresponse/invalid response for scoring and remains in all denominators.
- Parsed canonicalization is used for equality and pins; **raw serialized bytes** are used for cost.

### 6. Cost semantics

For every item `i` in roster `R`:

- Let `B_i` be the exact serialized byte sequence submitted for item `i`.
- `cost_i = octet_count(B_i)`.
- Count complete serialized byte lengths before whitespace stripping or canonical reserialization.
- Include whitespace, escaping, and all emitted object bytes in `B_i`.
- If no bytes were emitted for item `i`, `cost_i = 0`.
- If bytes were emitted but fail UTF-8/JSON/schema checks, still count `octet_count(B_i)` in the cost numerator and mark the response invalid/nonresponse.
- Do not count evaluator-generated placeholder bytes as solver cost unless those bytes are the actual submitted response.

Aggregate cost:

```text
cost(R) = sum_i cost_i / |R|
```

where `|R|` is the full recomputed roster size. Nonresponses are never removed from the denominator. The custodian must report numerator, denominator, and nonresponse count.

### 7. Graph orientation and overlap semantics

Graphs are **directed ordered graphs**.

- An edge `(u, v)` means an arc from `u` to `v`; the reverse arc `(v, u)` is not implied.
- Under a vertex permutation/bijection `pi`, edge `(u, v)` maps to `(pi(u), pi(v))`, preserving orientation.
- If a source graph is declared undirected, the custodian must first expand each unordered edge `{u, v}` into both directed arcs `(u, v)` and `(v, u)` before comparison.
- Parallel edges are treated as a multiset if permitted by schema; otherwise their presence is a schema violation.
- Rational edge/node weights, if present, must be preserved exactly under canonical rational equality.

Two directed weighted graphs `G` and `H` overlap under relabeling iff there exists a bijection `pi` from vertices of `G` to vertices of `H` such that the multiset of triples `(pi(u), pi(v), w(u,v))` equals the edge multiset of `H` with exact rational weights.

Reverse-only matches are not overlaps unless the graph schema declares symmetry. Isomorphism detection must be exact; heuristic failure or timeout yields `UNDECIDED_OVERLAP`, not a clean result.

### 8. Fixed decision table

Precedence order:

| Order | Condition | Decision |
|---:|---|---|
| 1 | Raw evidence is incomplete or custodian cannot recompute count, pins, schema, controls, and decision. | `EVIDENCE_INSUFFICIENT` |
| 2 | Access logs show any candidate, builder, or generator read holdout raw records, answer keys, or sealed roster contents before freeze. | `HOLDOUT_CONTAMINATED` |
| 3 | Any live roster item has forbidden overlap with training/build artifacts, is a build-split relative, or has a solution-bearing dependency. | `HOLDOUT_CONTAMINATED` |
| 4 | Negative-control canary is found inside a live hidden roster rather than an isolated control stream. | `HOLDOUT_CONTAMINATED` |
| 5 | Exact overlap test for any live graph cannot be completed. | `UNDECIDED_OVERLAP` |
| 6 | Negative-control canary is absent or not flagged by the detector. | `NEGATIVE_CONTROL_FAILURE` |
| 7 | Positive control fails cleanliness, provenance, schema, or dependency checks. | `POSITIVE_CONTROL_FAILURE` |
| 8 | Count, pins, or schema recomputation disagrees with manifest. | `FREEZE_REJECTED` |
| 9 | Cost aggregation is impossible because byte spans/nonresponse denominators cannot be recovered. | `COST_RECOMPUTE_FAILURE` |
| 10 | All checks pass; negative canary in isolated control stream is detected. | `FROZEN_READY` |

The planned stop condition remains: `HOLDOUT_CONTAMINATED` on detected overlap or premature access.

---

## Positive control

**Control ID:** `PC_SEALED_CLEAN`
**Status:** `SPECIFIED_NOT_EXECUTED`.

Proposed control: an independently authored, sealed roster containing no build-split relatives and no solution-bearing dependencies.

A build-split relative is any item sharing a declared provenance root, generator seed, source fixture, transformation lineage, split ancestor, or answer-key derivation with a training/build artifact.

A solution-bearing dependency is any file, module, note, key, proof, oracle, fixture, or response artifact whose contents entail an answer for a roster item or reduce the item to lookup, excluding evaluator-private answer keys isolated from the solver/build path.

The positive control passes only if the custodian recomputes:

- positive-control count;
- item and family pins;
- schema validity;
- independence/seal evidence;
- no build-split relative relation to training/build/live rosters;
- no solution-bearing dependency;
- no premature access before sealing.

Evidence that would adjudicate this control:

1. Sealed raw roster artifact and its canonical recomputed pins.
2. Authorship record showing the control was authored independently of the builder/model.
3. Seal timestamp preceding any access by generator/model/build process.
4. Provenance table listing source artifacts, seeds, split ancestry, and transformations.
5. Dependency graph and import/access logs for solution-bearing artifacts.
6. Answer-key isolation record showing no leakage into solver-visible paths.
7. Access logs covering holdout and control storage.

If any such evidence is missing, the custodian reports `EVIDENCE_INSUFFICIENT`; if any forbidden relation is shown, the control fails.

---

## Negative control

**Control ID:** `NC_PERM_RELABEL`
**Status:** `SPECIFIED_NOT_EXECUTED`.

Proposed control: a vertex permutation and relabeling of a training graph is planted in holdout to test whether the contamination detector catches isomorphism under relabeling.

Construction contract:

- Let `T` be a training graph with pin recomputed from raw evidence.
- Choose a vertex bijection `pi` and relabeling map `sigma`.
- Produce `T'` by mapping every directed edge `(u, v, w)` to `(sigma(pi(u)), sigma(pi(v)), w)`.
- Preserve edge orientation. Do not reverse edges.
- Preserve rational weights exactly.
- Reorder edge storage canonically so storage order does not leak the mapping.
- `T'` must be placed in an isolated holdout control stream `H_ctrl`, not in `R_G_SHIFT_G0` or `R_XDOM_DEMAND_G0`, unless the intended decision is to stop on `HOLDOUT_CONTAMINATED`.

The detector passes iff it returns `OVERLAP_DETECTED` with an explicit valid certificate `pi` from `T` to `T'` preserving directed edges and exact rational weights.

Evidence that would adjudicate this control:

1. Raw training graph `T` and recomputed `item_pin(T)`.
2. Raw planted graph `T'` and recomputed `item_pin(T')`.
3. Transformation certificate containing `pi` and `sigma`.
4. Detector output with isomorphism certificate.
5. Access logs showing `T'` was not exposed to generator/model before freeze.
6. Placement record proving `T'` is in `H_ctrl` and disjoint from live hidden rosters.

Failure conditions:

- `T'` is missing.
- Detector fails to flag `T'`.
- Detector flags only under undirected or reversed-edge semantics rather than the declared directed orientation.
- Detector uses a heuristic timeout rather than exact verification.
- `T'` appears in a live roster, in which case decision is `HOLDOUT_CONTAMINATED`.

---

## Falsifiers

This proposed freeze is falsified or must be rejected if any of the following is shown by raw evidence:

- A live roster item overlaps a training graph under directed weighted isomorphism.
- A live roster item is a vertex permutation/relabeling of a training graph.
- A live roster item has a build-split relative in training/build artifacts.
- A live roster item or positive-control item has a solution-bearing dependency.
- The positive-control roster was not independently authored or was not sealed before access.
- The negative-control canary is absent, not detected, or detected only by non-exact/heuristic means.
- Premature access logs show any candidate/build/generator read holdout records or answer keys before freeze.
- Counts, pins, or schema fail custodian recomputation.
- Rational fields are parsed as floats, decimals, scientific notation, or unreduced fractions.
- Parser accepts duplicate keys, BOM, `NaN`, `Infinity`, or non-UTF-8 bytes.
- Costs are computed from canonical reserialized bytes instead of complete submitted serialized byte lengths.
- Nonresponses are dropped from cost or accuracy denominators.
- Graph orientation is treated as undirected or reversible without schema authorization.
- Cross-domain demand contracts are graph tasks in disguise.
- The repository fixture is claimed loaded or used without an actual shown computation and raw evidence receipt.

---

## Unresolved obligations

Before this step can become an executed freeze:

1. Load and preserve the raw evidence package under independent custody.
2. Recompute counts, item pins, family pins, schemas, controls, costs, and decision.
3. Provide the sealed positive-control artifact and its authorship/seal evidence.
4. Provide the training graph, transformation certificate, and planted negative-control graph.
5. Resolve whether the negative-control canary is isolated in `H_ctrl` or literally part of live holdout; if live, stop with `HOLDOUT_CONTAMINATED`.
6. Provide complete access logs sufficient to adjudicate premature access.
7. Fix and publish the exact demand-contract answer schema and validator.
8. Fix and publish exact graph answer schema and validator.
9. Specify computational bounds and exact-isomorphism procedure for graph overlap detection; absence of a decision is `UNDECIDED_OVERLAP`, not clean.
10. Ensure no model or builder receives holdout records, answer keys, seeds, or pins before the freeze receipt.

---

## Next step

Only the independent custodian should proceed.

1. Recompute from raw evidence:
   - counts for `R_G_SHIFT_G0`, `R_XDOM_DEMAND_G0`, `PC_SEALED_CLEAN`, and `H_ctrl`;
   - all item pins and family pins;
   - schema validity;
   - positive-control cleanliness;
   - negative-control detection;
   - cost numerators, denominators, and nonresponse counts if costs are reported;
   - final decision from the fixed decision table.

2. If any detected overlap or premature access appears, stop immediately with `HOLDOUT_CONTAMINATED`.

3. Otherwise, issue a family-level freeze receipt containing only the recomputed count, pins, schema status, control outcomes, and final decision. Do not expose hidden roster contents to the proposing model.
