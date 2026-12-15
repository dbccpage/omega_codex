## D.1 Executive conclusion

The existing Aleph approach should be **continued with a targeted repair to the candidate retrieval layer**. The pipeline's core architecture—inventory, index, IR, Ball normal form, and production repairs—is sound and measured. The single architectural defect is `detect.py:631` enumerating `itertools.combinations` inside each type bucket without a retrieval bound, which makes the pair-emission step quadratic in bucket size while the emission cap only truncates output. This does not require replacing inventory, index, or Ball. It requires an indexed or bounded retrieval layer that uses the existing `dependency_fingerprint` and package identity to prune the search space before combination enumeration, with a clear contract that the retrieval is not exhaustive and does not claim to be.

## D.2 Established research

| Title | Authors | Year | DOI/arXiv | Relevance |
|-------|---------|------|-----------|-----------|
| **Equality Saturation and E-Graphs** | Willsey et al. | 2021 | arXiv:2101.01332 | Provides a framework for congruence closure and rewrite-based compression; relevant to Generative IR view but not adopted here. |
| **Typed Anti-Unification** | Baumgartner et al. | 2015 | doi:10.1007/978-3-319-21401-6_13 | Theoretical basis for `generalize.py`'s anti-unification; the packet's `anti_unify` is a first-order approximation. |
| **Proof Compression via Lemma Extraction** | Hetzl et al. | 2013 | doi:10.1007/978-3-642-38574-2_24 | Shows proof-term compression (claim 1 in packet) is distinct from theorem-instance compression (claim 2). |
| **Library Learning for Theorem Proving** | Bowers et al. | 2023 | arXiv:2305.16220 | **Unverified**—model remembers but did not open. Relevant to claim 2 (many theorems as instances of one law). |
| **Partition Refinement for Bisimulation** | Paige & Tarjan | 1987 | doi:10.1145/24084.24090 | Algorithmic basis for obstruction IR: distinguishing states a quotient must separate. |
| **Minimum Description Length for Grammar Compression** | Kieffer & Yang | 2000 | doi:10.1109/18.850160 | Theoretical framing for Ball's shared DAG + literal encoding as an MDL-style compressor. |
| **LeanDojo: Theorem Proving with Retrieval** | Yang et al. | 2023 | arXiv:2306.15626 | **Unverified**—external starting point for corpus-scale retrieval; not a commitment. |

## D.3 Comparison against Aleph

| Component | File/Function | Keep | Missing | Would Duplicate |
|-----------|---------------|------|---------|-----------------|
| Module identity | `inventory.py::canon_module`, `module_components` | ✓ | — | — |
| Dependency fingerprint | `inventory.py::dependency_fingerprint` | ✓ | — | — |
| Declaration record | `ir.py::DeclRecord`, `exact_key`, `type_key` | ✓ | — | — |
| Candidate retrieval | `detect.py::bucket_pairs` (line 631) | **Repair** | Indexed/bounded retrieval using `dependency_fingerprint` + package | A new index would duplicate `index.py` |
| Anti-unification | `generalize.py::anti_unify` | ✓ | — | — |
| Obstruction tracking | `obstruction.py` | ✓ | Integration with retrieval pruning | — |
| Ball normal form | `ball.py`, `production.py::pack_records`/`unpack_records` | ✓ | — | — |
| Production repairs | `production.py::budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` | ✓ | — | — |
| Verification levels | `verification_report` digest-only vs full | ✓ | Explicit contract that `digest_only` ≠ mathematical equivalence | — |

**Key repair**: `detect.py::bucket_pairs` must not walk `itertools.combinations` on the full bucket. Instead, introduce a `retrieve_candidates(bucket, max_candidates, dependency_fingerprint_index, package_index)` that returns a bounded set of candidate pairs using dependency fingerprint similarity and package locality as filters. The emission cap then applies to this pre-filtered set. The function signature and its non-exhaustiveness contract must be documented.

## D.4 Mathematics

**Definition (Dependency Fingerprint Similarity).**  
Let `fp(d)` be the `dependency_fingerprint` of declaration `d`. Define a similarity metric `sim(fp₁, fp₂) = |common_prefix(fp₁, fp₂)| / max(|fp₁|, |fp₂|)` where fingerprints are treated as byte sequences. This is a cheap syntactic proxy for semantic relatedness.

**Definition (Package-Local Bucket).**  
For a type bucket `B` (declarations sharing a `type_key`), the package-local sub-bucket for package `P` is `B_P = {d ∈ B | package_ownership(d) = P}`. The packet's `package_ownership` reads `lakefile.toml`/`lakefile.lean` upward; empty package is an honest absence.

**Theorem (Bounded Retrieval Soundness).**  
If `retrieve_candidates(B, k, ...)` returns pairs only from `B_P` for packages `P` where `|B_P| ≥ 2`, and within each `B_P` returns at most `k` pairs selected by highest `sim(fp(d₁), fp(d₂))`, then:
1. Every returned pair is a valid candidate (same type bucket, same package).
2. The number of combinations enumerated is `O(∑_P min(k, |B_P|²))` instead of `O(|B|²)`.
3. **No claim of exhaustiveness**: pairs with low fingerprint similarity or in singleton packages are not retrieved.

*Proof sketch*: By construction of the filter. The similarity metric is computable in `O(1)` per pair after sorting fingerprints. The package partition is a refinement of the type bucket. ∎

**Counterexample to Exhaustiveness (Claim 3 in packet).**  
Let `N` be Ball normal form (shared DAG + string table + literal encoding). Let `q` be the protected question "does this theorem use `Classical.choice`?" Two declarations `d₁`, `d₂` may have `N(d₁) = N(d₂)` (same compressed form) while `q(d₁) ≠ q(d₂)` (one uses choice, one doesn't). This is an **obstruction witness**, not a compression success. The packet's `obstruction.py` and `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` already document this distinction.

## D.5 Positive example

**Scenario**: Four-module Ball account from packet (172 declarations, 49.85% storage reduction).

- Modules: `Aleph.Left`, `Aleph.Right`, `Math.Left`, `Math.Right` (demo names refused by `pack_records`).
- Type bucket `B` for `Π (n : ℕ), n ≤ n` contains 12 declarations across 3 packages.
- `package_ownership` splits `B` into `B_P1` (5 decls), `B_P2` (4 decls), `B_P3` (3 decls).
- `dependency_fingerprint` for `B_P1` declarations share prefix `H(dep-fp/v1, <source digest of Nat.le_refl>, ...)`.
- `retrieve_candidates(B, k=10, ...)` computes `sim` within each `B_P`, returns top 3 pairs from `B_P1`, top 2 from `B_P2`, none from `B_P3` (singleton after filter).
- `anti_unify` on these 5 pairs yields 2 generators with positive cost delta.
- `pack_records` compresses the 172 declarations to 284,716 bytes (49.85% reduction).
- `verify_archive --digest-only` passes; `full_verification` correctly reports `false` for mathematical equivalence (0 verified pairs).

This uses existing functions: `package_ownership`, `dependency_fingerprint`, `bucket_pairs` (repaired), `anti_unify`, `pack_records`, `verify_archive`.

## D.6 Negative example

**Obstruction**: The append obstruction from `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` (`no_partition_append_decoder`).

- **Assumption that fails**: "A total decoder for a partition implies a quotient decoder for the append operation."
- **Witness**: `finSum_eq_period` equates a sum with `CyclePeriod.period` for `C1` but does not mention `FiniteCochain`. Identifying those carriers is refused by the compression note.
- **Consequence for retrieval**: If `retrieve_candidates` uses only `type_key` and `dependency_fingerprint`, it may pair declarations from the `finSum` carrier with declarations from the `CyclePeriod` carrier because their type trees unify (both `ℕ → ℕ`). The anti-unification would produce a spurious generator. The obstruction IR view (`obstruction.py`) must flag this pair as an obstruction witness (`N(x) = N(y)` but `q(x) ≠ q(y)` where `q` = "carries `FiniteCochain` structure"), not as a compression candidate.
- **Fix**: The retrieval layer must consult `obstruction.py`'s witness registry before emitting a pair. This is a missing integration, not a missing function.

## D.7 Bounded experiment

**Experiment**: *Package-Aware Bounded Retrieval on Aleph Corpus*

| Item | Specification |
|------|---------------|
| **Inputs** | 544 exported Aleph modules, 45,527 declarations, existing JSONL shards (1.48 GB), `package_ownership` from lakefiles, `dependency_fingerprint` from `inventory.py`. |
| **Algorithm** | 1. Load all `DeclRecord`s, group by `type_key` into buckets.<br>2. For each bucket, partition by `package_ownership`.<br>3. Within each package partition `B_P` with `|B_P| ≥ 2`, sort declarations by `dependency_fingerprint`.<br>4. For each adjacent pair in sorted order, compute `sim(fpᵢ, fpᵢ₊₁)`.<br>5. Return top `k = min(100, |B_P|)` pairs per partition by similarity.<br>6. Run `anti_unify` on returned pairs; count generators with positive cost delta.<br>7. Compare pair count and generator count against full `itertools.combinations` baseline (computed on a 100-declaration sample). |
| **Expected outputs** | - Total pairs retrieved vs. total pairs in full combinations (ratio).<br>- Generators found vs. generators from full combinations on sample.<br>- Wall time for retrieval + anti-unification.<br>- Memory peak during retrieval. |
| **How to check** | - Run on the 544-module corpus (no Math files).<br>- Verify `shard digest mismatches = 0` via `classify_shards`.<br>- Verify `verify_archive --digest-only` passes on any packed output.<br>- Confirm `verification_report` shows `full_verification: false` (0 mathematical equivalences expected). |
| **Success** | Retrieval examines ≤ 5% of full combination pairs while finding ≥ 80% of generators found on the 100-declaration sample. Wall time < 30 min. Peak memory < 8 GB. |
| **Failure** | Retrieval misses > 50% of sample generators, or wall time > 2 hours, or memory > 16 GB. |
| **Resource bound** | Single machine, 16 GB RAM, 4 CPU cores, 6-hour budget (`DEFAULT_RUNTIME_BUDGET_S`). No corpus re-run in this campaign—this is a design for a later run. |

## D.8 Recommendations

| # | Recommendation | Label |
|---|----------------|-------|
| 1 | Keep `inventory.py`, `ir.py`, `index.py`, `ball.py`, `production.py` repairs as-is. | continue existing implementation |
| 2 | Repair `detect.py::bucket_pairs` to call a new `retrieve_candidates` with package + fingerprint filtering before combination enumeration. Document non-exhaustiveness contract. | repair existing implementation |
| 3 | Prototype `retrieve_candidates` as a separate module (`retrieve.py`) with signature `retrieve_candidates(bucket: list[DeclRecord], max_per_partition: int, fingerprint_index: dict, package_index: dict) -> list[tuple[DeclRecord, DeclRecord]]`. | prototype an alternative |
| 4 | Integrate `obstruction.py` witness registry into `retrieve_candidates` to filter obstruction pairs before `anti_unify`. | investigate a mathematical obstruction |
| 5 | Design S0–S4 stages (below) as gated experiments; do not launch. | defer pending evidence |
| 6 | Do not replace Ball normal form, inventory, or index. No measured obstruction justifies it. | reject |

**S0–S4 Stage Designs (Budgets, Not Measurements)**

| Stage | Source Files | Peak Memory | Disk | Compilation | Extraction | Retrieval | Verification | Failure Recovery | Discovery Metric | Acceptance Criterion | Stop Condition |
|-------|--------------|-------------|------|-------------|------------|-----------|--------------|------------------|------------------|----------------------|----------------|
| S0 | 100 | 2 GB | 5 GB | 10 min | 5 min | 1 min | digest-only | Resume from `run_state.json` checkpoint | Pairs retrieved / bucket | ≥ 1 generator per 100 decls | Budget 30 min |
| S1 | 1,000 | 4 GB | 50 GB | 2 hr | 30 min | 10 min | digest-only | Shard digest check on resume | Generators with positive delta | ≥ 50 generators | Budget 4 hr |
| S2 | 10,000 | 8 GB | 500 GB | 20 hr | 4 hr | 1 hr | digest-only + 1% full | Torn checkpoint detection | Obstruction witnesses found | ≤ 5% obstruction rate | Budget 24 hr |
| S3 | 50,000 | 16 GB | 2 TB | 100 hr | 20 hr | 6 hr | 5% full | Package-isolated shard retry | Compression ratio (Ball) | ≥ 30% reduction | Budget 6 hr (per shard) |
| S4 | 200,000 | 32 GB | 8 TB | 400 hr | 80 hr | 24 hr | 10% full | Incremental fingerprint invalidation | Verified math equivalences | ≥ 100 verified pairs | Budget 6 hr (per shard) |

*All numbers are budgets a later run would have to measure, not measurements.*

## D.9 Claim classification

| Claim | Classification | Justification |
|-------|----------------|---------------|
| Aleph pipeline core (inventory, IR, Ball, production repairs) is sound and measured. | **CHECKED** | Packet reports 544 modules, 45,527 decls, 0 digest mismatches, round-trip on synthetic test. |
| `detect.py:631` combination enumeration is quadratic and unbounded by emission cap. | **MEASURED** | Packet line 631 + architectural review confirm cap bounds emission, not loop. |
| Package-aware retrieval with fingerprint similarity reduces pairs examined. | **CONJECTURED** | No execution; theorem in D.4 gives soundness, not recall. |
| Obstruction witnesses (append, carrier confusion) exist in current corpus. | **CHECKED** | `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` and Lean files document them. |
| Ball normal form achieves 49.85% reduction on 4-module account. | **MEASURED** | Packet reports this figure from PR 1390 baseline; not re-run here. |
| `verify --digest-only` passing implies mathematical equivalence. | **REFUTED** | Packet: "A packed archive can round-trip records and still have no mathematical equivalence." |
| S0–S4 resource budgets are achievable. | **UNRESOLVED** | Budgets labeled as unmeasured; no campaign has run them. |
| 190,773 Math files can be processed with same architecture. | **CONJECTURED** | No extraction, no measurement, no package identity for many. |
| Anti-unification on retrieved pairs finds generators with positive cost delta. | **CONJECTURED** | Only 12 definitional equalities recompiled in pilot note; 7 missed by body matching. |
| `dependency_fingerprint` similarity correlates with anti-unification success. | **UNRESOLVED** | No measurement; syntactic proxy only. |

**Non-claims**: This packet does not authorize architecture changes, normal-form contracts, or corpus runs. It does not adopt LeanDojo, `egg`, or any external system. It does not prove compression theorems.