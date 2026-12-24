# M1 §9 — Acceptance mapping Q01–Q16 (design level)

M1 obligation: query-to-constraint mapping with failing witnesses.
Execution on real/staging data is M3 (Q01–Q06, Q09–Q10, Q12,
Q14–Q16; finite controls for Q07/Q08/Q11; source sample Q13).
"Finite-checked" below means `tests/check_m1_finite.py` on the stated
instances only. Cost: unmeasured everywhere at M1 (no live data);
M3 measures on bounded staging data, §8 workloads later.

| ID | Distinction / constraint | Query or check | Failing witness | Layer |
|---|---|---|---|---|
| Q01 | membership M:N + `alias` history; directory ≠ membership | `resolve_alias` as-of; membership join | `ANA-666-…` resolving to current directory identity with upgraded status; `atlas/papers/…` unresolvable | SQL + validation (acyclicity) |
| Q02 | span identity (rev, byte range); occurrence vs unit | `unattached_spans`; segmentation-manifest coverage diff | repeated sentence counted once; unextracted passage invisible to antijoin | validation + editorial sampling |
| Q03 | alternative = OR-of-ANDs; candidate ≠ accepted; release membership separate | `missing_units_simple`, `missing_units_composite` | 3 unmapped → <3 witnesses; partial bundle reported registered; stale revision, weak candidate, or fidelity-inadmissible target (specialization vs exact `required_scope`) registering; duplicate-join fan-out — **finite-checked** | SQL |
| Q04 | claim_revision + context/term versions; features separate | accepted claims lacking kind/context/evidence join | definition version changed, prose unchanged, no flag | SQL + editorial |
| Q05 | lineage events; alias ≠ identity; composite FK | pre-split reconstruction via `lineage_input`; alias cycle check | pre-split statement returned as a split child; claim ID paired with another claim's revision (FK-rejected) | SQL + validation |
| Q06 | premise_use (step, slot); typed relations; rank | `inferences_missing_slots`; rank-decrease validation | same lemma twice collapsed to one use; groundless cycle accepted; reciprocal citation rejected | SQL + validation + checker |
| Q07 | binder identity ≠ text; per-obligation discharge | `external_obligations` | two identical-text binders, discharge one, external set empty — **finite-checked** (model) | checker + SQL record |
| Q08 | fidelity/direction; `fidelity_admissible(fidelity, direction, required_scope)` (14 policy rows, fail-closed); policy-scoped routes; footprint | exact-binding query + admissibility predicate | finite specialization reported exact; false antecedent counted as support; axiom policy change invisible | checker + validation |
| Q09 | custody states; review issuer/policy/supersession; digest ≠ identity | positive+negative runs + custody + original receipt retrieval | deleted source erasing receipt; fabricated approval accepted; mirror-only shown current; hash change under rewrite missed | SQL + validation |
| Q10 | routes evaluated separately; AND/OR premise semantics; transitive dependency closure | `routes_surviving_retraction` (recursive closure, conservative-union fence) | retract B kills {D}⇒C route; direct-only check false-surviving A←B←retracted; or universal-classical + finite-constructive pooled — **finite-checked** (model) | validation |
| Q11 | structured identity vs flattened display; compression guarantees (1)–(3) | AIR-C01/AIR-C02 finite controls; quoted-name round-trip | [A,"B.C"] vs [A,B,C] parent collapse; observational agreement claimed as executable update — **finite-checked** | formal/finite check |
| Q12 | occurrence-level binding; domain in context | TS-01 two-occurrence comparison; domain change ⇒ new comparison row | similar phrasing reported shared; domain change reusing old verdict | editorial + SQL |
| Q13 | artifact custody/origin/license fields (candidate: custody; license/origin to add at M4) | unresolved-dependency / missing-origin query on source sample | archive-only rows counted active; moved source irreproducible | validation |
| Q14 | release pinning (components, policy, projector); migrated ≠ strict | release reconstruction vs expected graph/receipts; count reconciliation (4,802/11,231; 23,661 vs 23,668 at pin — §2, reconcile at M0) | same commit, new policy, indistinguishable release; path-bound historical receipt rewritten | validation |
| Q15 | insert-only revisions; idempotent keys; release-pinned reads; UNKNOWN/PARTIAL on fuel exhaustion | interrupted-import / duplicate-submission / stale-writer fixtures (M3) | duplicate retry minting second revision; mixed-release read; bounded search reporting absence | SQL + validation |
| Q16 | alias/path resolution against selected tree; historical vs active links | active-reference resolution report with denominator (M0-R/M3) | active `atlas/documentation/…` or `dag/` link resolving to wrong version or silently to historical target | validation |

Deferred checks stay visible: Q13 license/origin columns, full
temporal exclusion constraints, and bitemporal registry audit are
named gaps, not silent omissions (see `02_…md` deviations).
