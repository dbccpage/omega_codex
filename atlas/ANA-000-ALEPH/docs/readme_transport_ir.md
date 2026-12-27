# Transport IR slice (`aleph_ir/transport_ir.py`)

AuthorityEffect: None. Written against main pin
`93bb1b931103e483e50c385f448a72ea869d601d`; repaired through PR #1503
reviews (authority, canonicalization, obstruction scope, immutability,
exact equality, identity boundary). No shims: one new module and one
test file, rewiring nothing, reusing `aleph_ir/component_boundary.py`
by import. It does not touch the PR #1500 files, `verify.py`, or the
index schema.

## Terminology (read this first)

Coordinated with PR #1500's caller-asserted vs checker-validated
distinction:

- A `TransportRecord` with no refusals is **shape-complete**
  (`shape_complete` / `record_complete`, status `"shape-complete"`),
  **never "verified"**. There is no `verified` attribute and no status
  `"verified"` from structural validation. Replay (`replay_claimed`),
  axioms, environment kind, toolchain, adapter, residuals, and costs are
  **caller-asserted claims**; shape checking establishes only that they
  are present and well-formed. `replay_status` is `"caller-asserted"` or
  `"not-claimed"`; `checked_status` is `"unresolved"` because no
  checker-evidence type exists in this module, and
  `promote_to_checked(...)` refuses (`checked-replay-unresolved`) for any
  caller-supplied evidence object — a record cannot self-authorize.
  **Future checked edges do not gain authority from shape completeness**;
  only a checker (verify.py) discharging the claims can mint one.
- An `ObstructionRecord` is **claimed/proposed** (`status="claimed"`,
  `evidence_class="caller-asserted"`): asserted report/demand values,
  witnesses possibly `MISSING`. A `CheckedObstructionRecord` is
  **finite-checked** (`status="checked-finite"`): distinct witnesses in a
  supplied carrier with report/demand evaluated at them.
- Costs are **declared, not measured** (`CostAccount.status =
  "declared-not-measured"`). A declared ratio is not verified
  compression; zero declared costs do not establish a cost-free
  transport. Declared costs are available for shape-incomplete records
  too — completeness and cost declaration are separate facts, neither
  verifies the other. Likewise `route_failed_transport` is not gated on
  shape completeness: a shape-complete record can still fail checking,
  and a refused record is not thereby explained; the obstruction's own
  evidence class (proposed vs checked) is what matters.
- Record equality/hash are **exact canonical-preimage** equality.
  Digests (`signature`/`fingerprint`/`content_key`) are indexes only:
  a digest collision makes nothing equal and nothing a candidate.
  Structural-signature *match* is candidate only, never equivalence.

## Canonical equality and content addresses

One typed canonical encoding (format v2) is used throughout kernel,
factorization, obstruction, and decoder: every admitted type is tagged
(`none`/`bool`/`int`/`str`/`fraction`/`list`/`tuple`/`dict`), so
`True` vs `1`, `Fraction(1,1)` vs `1`, `Fraction(3,4)` vs
`["fraction",3,4]`, `1` vs `"1"`, and tuple vs list are all distinct.
The identifications are exactly: dict key order, `Fraction`
normalization (which is the value), and **subclass-to-base value
identification** — an `IntEnum` member is its `int` value, a `str`
subclass (incl. `StrEnum`) is its string value, and
`list`/`tuple` (incl. `namedtuple`)/`dict`/`Fraction` subclasses are
their base-type values; snapshots thaw as the base types and subclass
identity is not recorded (encode it explicitly, e.g. `["my-enum", v]`,
if it matters). Floats, sets, bytes, non-string dict keys, lone
surrogates (`invalid-unicode`), cyclic values (`cyclic-value`), and
nesting past depth 100 (`excessive-nesting`) refuse with stable codes.

Limits are admission/resource policy, not mathematics: carrier
10,000, depth 100, nodes 100,000 per value, int magnitude 2048 bits.
Refusal (`carrier-too-large`/`excessive-nesting`/`value-too-large`)
establishes nothing about factorization, obstruction, or equivalence.
Integer magnitude is bounded at `MAX_CANONICAL_INT_BITS = 2048` bits
(at most 617 decimal digits, below Python's smallest configurable
int↔str digit limit): a larger `int` — including a `Fraction`
numerator/denominator, a cost, or a ratio denominator — refuses
`value-too-large` instead of reaching JSON/repr as a bare `ValueError`
at the 4300-digit conversion limit. The bound is fixed, not read from
the interpreter, so content addressability is environment-independent.
In a `TransportRecord` a huge field is recorded inadmissible: the
taxonomy names the field (`invalid-adapter`, `invalid-cost:<field>`, …),
the record is never shape-complete, and `content_key()` refuses
`not-content-addressable`. Inadmissible records compare equal only to
themselves (identity) — two distinct inadmissible records (cyclic vs
float adapter, say) are never equal for sharing refusals. Separately
admissible fields stay addressable when assembled: digests are built
from stored snapshots, so wrapper depth/nodes are not re-charged.

Because preimages changed, content-address versions bumped:
`decl-identity/v2`, `law-fp/v2`, `transport-record/v2`,
`obstruction-record/v2` (new: `structural-law-sig/v1`,
`checked-obstruction/v1`). V1 keys are not comparable to v2 keys; any
stored v1 key must be recomputed, not migrated by equality.

Records are immutable: attribute reassignment/deletion raises
`FrozenInstanceError`, mutating caller-held inputs or returned
payloads cannot change a record, its key, hash, or predicates, and
hashable records stay usable as dict keys for their lifetime
(ordinary Python immutability, not a same-process security boundary;
minting gates are API discipline). Malformed record
fields are recorded and reported by the refusal taxonomy (e.g.
`relation=[]` → `invalid-relation`, never `TypeError`); a record with an
inadmissible field (cyclic/float adapter, …) has no content address
(`not-content-addressable`).

## Ideas mapping

| Lean idea | Python realization |
|---|---|
| ComponentBoundary: flatten forgets quoting/boundaries; `A.B.C` vs `A.«B.C»` collide; parent/arity/last-component repair datum (partial separator, not identity) | `DeclIdentity(module, name, exact_key)`; `identity_key()` = module/name split + quoting + `exact_key`; display report-only; `repair_datum()` partial (blind to split,
non-last quoting, exact key, parent-display collisions);
`stable_with` preserves the module/name split (still weaker than
identity), `flattened_stable_with` is the weaker flattened predicate;
`display_collision` / `find_display_collisions`; `identity_from_display()` always refuses |
| Hashes index, never prove; identity ≠ similarity | `LawFingerprint`: declaration-specific, preimage `law-fp/v2` includes the subject's **complete** `identity_key()` (module/name boundary preserved). `StructuralLawSignature`: subject-free signature for candidate discovery. `law_candidate_match` = `candidate` iff structural signatures agree; fingerprints of different declarations differ even for candidates. No discovery engine here |
| Transport with explicit residuals; loss routes to a taxonomy | `TransportRecord`: src/dst `DeclIdentity`, relation/direction allowlists, adapter tree, context telescope, obligations/discharged, residuals (`None` undeclared refused, `()` declared-none), caller-asserted environment/toolchain/replay/axioms/costs. `refusals()` / `completeness()`; `content_key()` = `transport-record/v2` over all fields, endpoint identity keys |
| Kernel `O pi need a b`, `Cert` | Claimed: `ObstructionRecord` / `make_obstruction` (asserted equal reports, unequal demands, distinct present witnesses; `MISSING` sentinel distinct from `None`; supplied carrier never bypassed by missing witnesses). Checked: `make_checked_obstruction(carrier, report, demand, left, right)` evaluates maps **at the two witnesses only** — a callable raising (or an inadmissible sequence value) at a non-witness element does not refuse a valid witness pair, and nothing is claimed about report/demand elsewhere. `route_failed_transport(..., mode=None|"proposed"|"checked")` links by content key (caller-asserted association: checked explains the supplied maps on the supplied carrier only; no map/endpoint binding is recorded, so attachment does not establish the transport failed): explicit `mode` selects the route, otherwise supplying either checked map selects checked and no maps selects proposed. Proposed may carry a `carrier` as a **ghost-witness check** (witnesses present, distinct, in-carrier; claimed values still unevaluated, status stays `claimed`). Partial checked inputs never downgrade to proposed, and extraneous inputs for the selected route refuse `ambiguous-route-input` (partial checked without claimed values: `incomplete-checked-obstruction-input`; unknown mode: `invalid-route-mode`) |
| Fence / empty source | Empty carrier has no O witness (`empty-carrier` for obstructions). Factorization there is **vacuous**, not false: `factors_finite([], …)` returns the empty finite decoder with `vacuous=True`. Lean's `empty_source_no_O_and_no_factors` is the specific `Unit → Empty` total-decoder case; a total `Factors` decoder needs a codomain inhabitant (`factors_iff_fiberConstant` assumes `[Nonempty Q]`). Refusing the vacuous finite decoder would be evidence policy, not mathematics |
| Kernel `kernelPattern`, `Joint` least repair, `Factors` | `kernel_pattern` / `joint_pattern` / `meet_partitions` return one **canonical partition representation** (elements and blocks canonically ordered), so `kernel(Joint) == meet(kernel, kernel)` as tuples. Meet uses element-to-block indexing. `factors_finite` returns a `Decoder` keyed by canonical typed equality (lookup by original report value, incl. unhashable/`True`/`1`/`Fraction(1,1)`; `Decoder.get(missing, default)` returns the default per `Mapping`, while an inadmissible key — float/cyclic/huge — still refuses stably), independently revalidated on every carrier element, or a finite-checked obstruction. The decoder is finite/partial (observed reports only); totality is a separate claim. `FactorsResult` enforces its invariants at construction (`invalid-factors-result`): exact-bool `factors`/`vacuous`, exactly one of decoder/obstruction, consistent with the flag, `obstruction_pair` equal to the checked obstruction's distinct witnesses, `vacuous` exactly for the empty decoder — a hand-built result cannot claim both/neither |
| Erasure `noScalar`; Capacity presentation-relative cost | `CostVector(adapter, residual, certificate, generator, substitution)` exact ints, no total/scalar. Only scalar: `declared_collection_ratio` → exact `Fraction` of the five-coordinate sum over a caller-supplied denominator that is part of the declared presentation. The ratio carries different (less) information than the vector — many vectors share one ratio. Costs default undeclared (`None` → `undeclared-cost:<field>`), distinct from declared zero; generator/substitution must likewise be declared explicitly, and the short aliases (`cost_vector`/`collection_ratio`/`ratio_exact`) are removed so names keep "declared". `collection_sum_for_ratio` is the ratio numerator only, not a cost total/order. `cost_account` records presentation, denominator, shape completeness, and `declared-not-measured` status separately; `CostAccount` enforces that status at construction (`invalid-cost-status` — a hand-built account cannot claim measured/verified), plus a `CostVector` vector, nonempty presentation, exact-bool `shape_complete`, and a `None`/exact-positive in-bound denominator |
| Capacity anti-smuggling, corrected | Identical endpoints do **not** imply an identity endomorphism: a claimed automorphism/loop on identical endpoints is representable with its adapter; do not fabricate a distinct `exact_key` for it. Distinct identities do **not** imply an identity-shaped adapter is impossible: a claimed rename/unfolding is representable. Distinct endpoints still require an adapter tree (`missing-adapter`). Shape records these claims; a checker validates them |

## Refusal taxonomy (TransportRecord)

`invalid-src`, `invalid-dst`, `invalid-relation`, `invalid-direction`
(any malformed/unhashable value, stably), `missing-adapter`,
`invalid-adapter`, `invalid-context` (malformed/duplicate telescope),
`invalid-obligations` / `duplicate-obligations`, `invalid-discharged` /
`duplicate-discharged`, `undischarged-obligations`,
`discharged-not-obligated`, `undeclared-residuals`, `invalid-residuals`,
`environment-not-full-manifest` (anything other than exactly
`full-environment-manifest`), `missing-toolchain`, `replay-not-claimed`
(`replay_claimed` must be exactly `True`, not `1`), `invalid-axioms`,
`sorry-axiom`, `invalid-cost:<field>` (bool/negative/float/non-int),
`undeclared-cost:<field>` (cost omitted/`None`).
Removed: `identity-with-adapter` and
`identity-adapter-for-distinct-endpoints` (see Capacity row above),
`replay-not-passed` (renamed; the claim is caller-asserted),
`incomplete-transport` / `transport-not-failed` gates on cost/routing
(shape completeness neither prices nor explains).

Construction of `TransportRecord` is permissive so incomplete evidence
can be recorded and refused by taxonomy; `DeclIdentity`,
`LawFingerprint`, `StructuralLawSignature`, obstruction records, and
`CostVector` refuse malformed values at construction (`RefusalError`
with a stable `.code`). Finite APIs refuse malformed carriers
(`invalid-carrier`: only list/tuple/range), values, and partitions
(`invalid-partition`) stably; a report/demand callable that raises is
reported as `report-evaluation-failed` / `demand-evaluation-failed`
with the original exception chained.

## Fences — what this does not establish

- No equivalence, definitional equality, law validity, replay, axiom
  audit, or cost measurement. Shape-complete ≠ checked ≠ verified;
  candidate ≠ equivalent; claimed obstruction ≠ checked obstruction;
  declared ratio ≠ verified compression; zero declared cost ≠ cost-free.
- Identity is only as good as the producer's components + `exact_key`;
  display strings are never upgraded to identity; `exact_key=None` is a
  distinct state, not a wildcard.
- Finite checks are exhaustive only over the supplied carrier
  (≤ 10,000 canonically distinct elements) and supplied maps. The finite
  decoder is defined on observed report values only. Bounds are checked
  before materialization: a huge `range` carrier (or report/demand
  range) refuses by arithmetic length, and a partition whose block
  lengths total over the bound refuses `carrier-too-large` before any
  element is snapshotted (bound precedes element validity there).
- Nothing is persisted: no index schema change, no rows written, no
  `__init__.py` export added (landing-change work, below).

## API breaks retained from the repair (vs the original PR #1503 slice)

These are deliberate and retained; callers of the original slice must
adjust rather than expect compatibility:

- **Keyword-only construction**: `TransportRecord`, `ObstructionRecord`,
  `CheckedObstructionRecord`, `LawFingerprint`, and
  `StructuralLawSignature` take keyword arguments only (the originals
  were positional dataclasses); `make_obstruction` /
  `route_failed_transport` options remain keyword-only, and routing
  gained the explicit `mode` parameter. `DeclIdentity`, `CostVector`,
  `CostAccount`, and `FactorsResult` remain positional-or-keyword
  dataclasses.
- **Unhashable records**: `TransportRecord` and `Decoder` are unhashable
  (`__hash__ = None`) — equality is by content key / canonical entries,
  and inadmissible records have no content address to hash. Key dicts
  by `content_key()` where admissible. (`FactorsResult` hashability
  follows its fields, so a decoder-bearing result is unhashable too.)
- **`FactorsResult` changes**: `decoder` is a `Decoder` (a `Mapping`
  keyed by canonical typed equality), not a plain `dict`;
  `obstruction` is a `CheckedObstructionRecord`, not a claimed
  `ObstructionRecord`; a `vacuous` field was added and the empty carrier
  now factors vacuously instead of refusing; construction enforces the
  exactly-AlephCore/flag-consistency invariants above.
- **Witness sentinel**: missing obstruction witnesses are the `MISSING`
  sentinel, not `None` (`None` is a present value).
- **Terminology/status**: `verified` is gone (shape-complete /
  caller-asserted / unresolved, above), and content-address preimages
  are `*/v2` (v1 keys not comparable; digests unchanged by the final
  corrective pass).
- **Final-pass breaks**: attribute reassignment on snapshot records
  raises; equality is class-exact exact-preimage (digest collisions
  inert); `stable_with` preserves the module/name boundary with
  `flattened_stable_with` for the old weaker semantics; costs default
  undeclared, not zero; declared-cost aliases removed.

## Integration steps (corrected; none done here)

1. **Checker evidence first** (`aleph_ir/verify.py`, separate change):
   define the explicit checker-evidence type that discharges a
   transport record's caller-asserted replay/axiom/environment claims
   (actual clean recompile, `#print axioms`, full-manifest digest).
   Until it exists, checked status stays `unresolved` and no checked
   edge may be minted from shape completeness. Map verify's fine
   classes onto the relation allowlist explicitly rather than passing
   strings through.
2. **Index** (separate schema change, not done here): if transport /
   obstruction rows are added, key them by the v2 `content_key`, store
   `status` (`shape-complete`/`refused`, `claimed`/`checked-finite`)
   and refusals verbatim, resolve src/dst through seam-aware identity
   (components + `exact_key`, not display strings; audit display
   collisions before backfill), and never store a `verified` flag
   derived from shape. Checked edges reference checker evidence from
   step 1, not merely the transport record. Recompute any v1 keys;
   do not equate them with v2.
3. **Detect** (`aleph_ir/detect.py`): `LawHit` → `StructuralLawSignature`
   for candidate discovery and `LawFingerprint` (with complete subject
   identity) for declaration-specific records; signature-equal hits
   across declarations are candidate pairs for verify, recorded as
   `candidate` only. Candidate pairs may mint shape-incomplete
   `TransportRecord`s so the refusal taxonomy tracks what is owed.
4. **Landing**: add `transport_ir` to `aleph_ir/__init__.py` exports,
   run the full regression (`tests/run_regression.py`) plus this test
   file in-tree, and only then consider retiring ad-hoc
   candidate/evidence dict shapes the records replace (single owner, no
   forwarding shims).

## Tests

`tests/test_transport_ir.py` (unittest, 82 tests): display collision and
repair datum, typed canonical encoding distinctions (Fraction/list,
bool/int, int/string, nested tagged lookalikes, dict ordering,
tuple/list), malformed-value refusals (cyclic, invalid unicode, depth),
fingerprint module/name boundary and identity-vs-similarity,
shape-complete-never-verified and no self-authorization, endomorphism /
identity-shaped-adapter representability, malformed-field taxonomy
(`relation=[]` regression), mutation immunity for all record types,
claimed vs checked obstructions (missing sentinel, same-witness,
evaluated maps), proposed vs checked routing, canonical partitions
(joint = meet ordering counterexample), decoder typed collisions
(bool/int, Fraction/int, unhashable vs JSON string), vacuous empty
carrier, declared-cost account and ratio information loss, the D1–D5
audit regressions (huge-int `value-too-large` across
canonical/report/carrier/adapter/cost with the 2048-bit boundary,
subclass-to-base identification, proposed-with-carrier ghost witnesses
and ambiguous/partial routing, inadmissible-record inequality,
`Decoder.get` defaults, `FactorsResult`/`CostAccount` invariant
refusals, range/partition bounds before materialization, witness-only
checked evaluation), final-pass regressions (attribute reassignment on every snapshot
class, mocked digest collision, module/name boundary and partial
repair datum, assembled-field addressability, duplicate canonical
dict keys, zero-vs-undeclared cost, checked-route binding fence), and
an exhaustive Boolean check: all report/demand assignments on
carriers of sizes 1–4 (340 cases) verifying Factors iff
ker(report) ⊆ ker(demand) iff no obstruction, joint refines both
kernels, is the coarsest common refinement, equals their meet
exactly, and factors yields a decoder evaluated on every element or
an independently revalidated checked obstruction.

Run (in-tree, once landed beside `component_boundary.py`):

```sh
python3 -m unittest tests.test_transport_ir -v
```
