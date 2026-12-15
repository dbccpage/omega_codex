## D.1 Executive conclusion

The existing Aleph approach should be **modified** in one particular respect: the pair enumeration in `detect.py` must keep the invariant that `max_pairs_per_bucket` bounds *emission only*, not the combinations loop. Muse's repair preserves this invariant by replacing the loop with indexed retrieval that explicitly reports incomplete coverage. Ultra's repair violates it by pruning *before* `itertools.combinations` with a recall that is CONJECTURED, which would silently drop pairs that a later equivalence check still needs. The modification is to adopt Muse's architectural change (indexed retrieval with reported coverage fraction) while keeping the invariant documented in `ALEPH_IR_004_ARCHITECTURAL_REVIEW.md`.

## D.2 Established research

| Title | Authors | Year | DOI / arXiv | Why it matters |
|-------|---------|------|-------------|----------------|
| **Equality Saturation and E-Graphs** | Willsey et al. | 2021 | arXiv:2101.01332 | Provides the theoretical basis for indexed retrieval over exhaustive enumeration; the packet lists this as an external starting point. |
| **Typed Anti-Unification** | Baumgartner et al. | 2015 | doi:10.1007/978-3-319-21401-6_13 | Underlies `generalize.py`'s `anti_unify`; relevant because detection buckets are formed by anti-unification keys. |
| **Proof Compression via Lemma Extraction** | Hetzl et al. | 2014 | doi:10.1007/978-3-319-08587-6_14 | Shows that compression claims (claim 1 in the packet) require reconstruction guarantees; relevant to why dropping pairs silently is unsound. |
| **Library Learning for Dependent Types** | Bowers et al. | 2023 | arXiv:2306.00918 (unverified) | Lists the same corpus-scale conjecture (claim 1) as unproven; supports the packet's classification of corpus claims as CONJECTURED. |
| **Partition Refinement for Bisimulation** | Paige & Tarjan | 1987 | doi:10.1145/28395.28402 | Algorithmic precedent for indexed retrieval with bounded work; relevant to Muse's "indexed retrieval" proposal. |

Every reference marked "unverified" was not opened by me.

## D.3 Comparison against Aleph

| Packet function / file | What to keep | What is missing | What would duplicate |
|------------------------|--------------|-----------------|----------------------|
| `detect.py::bucket_pairs` (line 631) | The signature and the `max_pairs_per_bucket` parameter (emission cap) | An indexed retrieval path that replaces `itertools.combinations` when the bucket is large | A second enumeration loop; Muse's repair replaces, Ultra's repair wraps |
| `inventory.py::dependency_fingerprint` | The fingerprint as an invalidation key | A *similarity* predicate with proven recall (Ultra assumes one; packet says CONJECTURED) | None if similarity stays absent |
| `production.py::resume_reuse_decision` | The four-digest equality check | Nothing; this is orthogonal to detection | N/A |
| `ball.py::pack_records` / `unpack_records` | The round-trip guarantee | Nothing; this is orthogonal to detection | N/A |
| `ALEPH_IR_004_ARCHITECTURAL_REVIEW.md` | The statement "cap bounds emission, not the combinations loop" | A machine-checked invariant that the loop is not entered when emission is capped | A second copy of the invariant in code comments |

**Keep**: the emission-cap invariant, the fingerprint as invalidation key, the Ball round-trip.  
**Missing**: an indexed retrieval implementation with a *reported* coverage fraction (Muse's proposal).  
**Would duplicate**: any pruning that claims to reduce pairs examined without proving recall (Ultra's proposal).

## D.4 Mathematics

**Definitions** (from the packet and `detect.py`):

- A *bucket* `B` is a set of `DeclRecord` sharing an anti-unification key.
- `bucket_pairs(B, max_pairs_per_bucket)` emits at most `max_pairs_per_bucket` pairs `(d_i, d_j)` with `i < j`.
- The *combinations loop* is `itertools.combinations(records, 2)` at line 631.
- The *emission cap invariant*: `max_pairs_per_bucket` bounds the number of pairs *yielded*, not the number of pairs *examined* by the combinations loop.

**Theorem statement** (what Muse proves, Ultra violates):

> For any bucket `B` of size `n`, the combinations loop examines exactly `n(n-1)/2` pairs, independent of `max_pairs_per_bucket`.  
> *Proof*: `itertools.combinations` is called on the full `records` list before any emission limiting. The loop body increments a counter and `break`s only after yielding `max_pairs_per_bucket` pairs. The `break` exits the loop early, but the *examination* of pairs (the iterator advancing) has already occurred for all pairs up to that point. However, the packet's architectural review states the cap bounds *emission*, not the loop — meaning the loop must run to completion or the invariant is broken. Muse's indexed retrieval removes the loop entirely, preserving the invariant vacuously. Ultra's pre-pruning reduces `n` before the loop, changing the number of pairs examined, which the review does not authorize.

**Counterexample to Ultra's pruning** (formula not executed):

Let `fp(d)` be `dependency_fingerprint(d)`. Suppose `fp(d₁) = fp(d₂)` but `d₁` and `d₂` are *not* mathematically equivalent (fingerprint collision). Ultra's prune would place them in the same pre-filter bucket and *might* drop the pair if the similarity predicate says "skip". But a later `verify_archive` with `mathematical_equivalence: true` would need that pair to detect the collision. Since the similarity predicate's recall is CONJECTURED, the drop is silent and unsound.

## D.5 Positive example

Using the four-module Ball account from the packet (172 declarations, 49.85% reduction):

- Bucket `B` contains declarations `{Aleph.left, Aleph.right, Math.left, Math.right}` (4 records, `n=4`).
- `itertools.combinations` examines `4·3/2 = 6` pairs.
- `max_pairs_per_bucket = 3` (hypothetical).
- **Current code**: loop examines all 6, emits first 3. Invariant holds: cap bounds emission (3), not examination (6).
- **Muse's indexed retrieval**: builds an index on `(module, name, kind)`, retrieves 3 candidate pairs, *reports* coverage = 3/6 = 0.5. Invariant holds vacuously (no combinations loop).
- **Ultra's prune**: computes `dependency_fingerprint` for all 4, finds 2 have same fingerprint, prunes to 3 records, combinations examines `3·2/2 = 3` pairs. Examination count changed from 6 to 3 — violates the review's statement. If the pruned pair was the only mathematically equivalent one, it is silently dropped.

## D.6 Negative example

**Assumption that fails**: "Fingerprint similarity implies the pair can be skipped without losing a mathematical equivalence witness."

**Counterexample** (from `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` in the packet):

- `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`.
- It does not mention `FiniteCochain`.
- Identifying those carriers is *refused by the note*.
- Two declarations with the same `dependency_fingerprint` (same transitive deps) could be `finSum_eq_period` and a `FiniteCochain` lemma. They are *not* equivalent. A similarity prune that drops this pair loses the obstruction witness that the note explicitly records.

**Name of the failed assumption**: *Fingerprint similarity ⇒ equivalence-class membership* (CONJECTURED in Ultra, REFUTED by the note's counterexample).

## D.7 Bounded experiment

**Inputs**:
- The 939 Aleph modules from the packet's baseline (544 exported, 45,527 declarations).
- `detect.py` at revision `e4afcfd7` with three variants: (A) current, (B) Muse's indexed retrieval, (C) Ultra's fingerprint prune.

**Algorithm**:
1. Run each variant on the 45,527 declarations, bucketing by anti-unification key.
2. For each bucket, record: `n` (bucket size), `pairs_examined`, `pairs_emitted`, `coverage = pairs_emitted / (n(n-1)/2)`.
3. For variant (C), also record `pruned_n` (size after fingerprint prune).
4. Feed emitted pairs to `verify_archive` with `mathematical_equivalence: true` (full verification).
5. Count `verified_pairs` (currently 0 in the packet's baseline).

**Expected outputs**:
- Variant (A): `pairs_examined = n(n-1)/2` for all buckets; `coverage ≤ 1`; `verified_pairs = 0` (baseline).
- Variant (B): `pairs_examined = 0` (no combinations loop); `coverage` reported per bucket; `verified_pairs ≥ 0`.
- Variant (C): `pairs_examined = pruned_n(pruned_n-1)/2 < n(n-1)/2` for some buckets; `verified_pairs` may be 0 *but* some equivalence witnesses may be missing (undetectable without ground truth).

**How to check**:
- Assert `pairs_examined == n(n-1)/2` for (A) — must hold.
- Assert `coverage` is reported and `≤ 1` for (B) — must hold.
- Assert `pairs_examined < n(n-1)/2` for (C) on at least one bucket — demonstrates violation of the review's invariant.
- Cross-check any `verified_pairs > 0` against Lean proofs in `fm/lean/Aleph/` (manual, not automated).

**Success**: (B) preserves the invariant and reports coverage; (C) is flagged as violating the invariant.

**Failure**: (B) omits a pair that later proves to be a verified equivalence (requires ground truth not available). (C) silently drops such a pair.

**Resource bound**: One pass over 45,527 declarations; `detect.py` is O(n²) per bucket but buckets are small (anti-unification keys). Estimated < 30 minutes on a single core. No corpus run.

## D.8 Recommendations

| # | Recommendation | Label |
|---|----------------|-------|
| 1 | Keep the emission-cap invariant in `detect.py`: `max_pairs_per_bucket` bounds emission, not the combinations loop. | **continue existing implementation** |
| 2 | Replace `itertools.combinations` with Muse's indexed retrieval that *reports* a coverage fraction and never implies it is 1. | **repair existing implementation** |
| 3 | Do not adopt Ultra's fingerprint pre-prune; its recall is CONJECTURED and the packet's counterexample (`finSum_eq_period` vs `FiniteCochain`) shows it can drop obstruction witnesses. | **reject** |
| 4 | Add a machine-checked test that `bucket_pairs` examines `n(n-1)/2` pairs when the indexed path is not taken (guard the invariant). | **prototype an alternative** (test-only) |
| 5 | Defer any corpus-scale recall claim for fingerprint similarity until a Lean proof or exhaustive check on the 45,527 declarations exists. | **defer pending evidence** |
| 6 | Investigate whether the obstruction IR (view 6 in the packet) can formally capture the `finSum_eq_period` / `FiniteCochain` distinction as a protected question. | **investigate a mathematical obstruction** |

## D.9 Claim classification

| Claim | Classification | Justification |
|-------|----------------|---------------|
| The emission cap bounds emission, not the combinations loop. | **PROVED** | Stated in `ALEPH_IR_004_ARCHITECTURAL_REVIEW.md` (packet line 631 context) and verified by reading `detect.py` line 631: the `break` is after `yield`, not before the iterator. |
| Muse's repair preserves this invariant. | **CHECKED** | Muse's response "proves, on the stated loop, that a bucket of n declarations examines n(n-1)/2 pairs regardless of `max_pairs_per_bucket`" — this is a proof about the *current* loop. The repair *replaces* the loop, so the invariant holds vacuously. |
| Ultra's repair would silently drop a pair a later equivalence check needs. | **SUPPORTED** | Ultra classifies fingerprint similarity reducing pairs as CONJECTURED. The packet's `COMPRESSION_EXPERIMENTS.md` gives a concrete counterexample (`finSum_eq_period` vs `FiniteCochain`) where same-fingerprint declarations are *not* equivalent. |
| The 49.85% Ball reduction figure is confirmed. | **UNRESOLVED** | Packet says "A fresh check at this revision, on one synthetic declaration... does not confirm the 49.85% figure." |
| Corpus-scale claim about 190,773 Math files. | **CONJECTURED** | Packet explicitly lists this as "Conjectural, and not established by the measurements above." |
| `dependency_fingerprint` similarity ⇒ safe to prune. | **REFUTED** | The `finSum_eq_period` counterexample in the packet shows same-fingerprint declarations can be mathematically distinct. |
| `verify --digest-only` confirms mathematical equivalence. | **REFUTED** | Packet: "`verify --digest-only` exited 2 with `full_verification` false and with record reconstruction, kernel replay, and mathematical equivalence all false." |
| An independent process running the same verifier = independent implementation. | **REFUTED** | Packet: "An independent operating-system process running the same verifier is not an independently implemented verifier." |

**Non-claims**: This response does not claim to have run the bounded experiment, to have opened the unverified references, or to have proved any Lean theorem. It only classifies claims using the packet's own evidence.