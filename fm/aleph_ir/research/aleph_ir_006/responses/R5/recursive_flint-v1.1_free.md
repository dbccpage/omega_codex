## D.1 Executive conclusion

The central conclusion is that the cheap architecture for the corpus is the existing extraction → JSONL export → Ball packing pipeline, with digest-based reuse and bounded candidate emission, but it must not be read as a mathematical compression architecture. The measured baseline has 0 verified mathematical equivalences; round-trip and digest agreement are not reconstruction, kernel replay, or mathematical equivalence. The three-claim distinction must be preserved: (1) `P_i = G[sigma_i]` (proof-term compression, if every `P_i` reconstructs), (2) `T_i = F[theta_i]` (many theorems are instances of one law), and (3) `N(x) = N(y)` while `q(x) != q(y)` (`N` erases a distinction `q` still needs; that pair is an obstruction witness, not successful compression). Therefore the existing approach should be continued in its mechanical role (record transport via Ball packing, dependency fingerprints, package identity, digest-based resume), modified in the respect of candidate pair generation (replace the combinations loop with indexed or bounded retrieval), experimentally challenged on the mathematical compression claims (they are conjectural), and with corpus-scale claims deferred pending evidence. In one particular respect — candidate pair generation — the existing approach should be modified.

## D.2 Established research

All references below were not opened; each is marked unverified.

1. **Factors, fiber and quotient constructions** — file `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`. Authors: not stated. Year: not stated. DOI/arXiv: not stated. Status: unverified (not opened; packet reports it as a Lean declaration present at this revision). Why it matters: the packet distinguishes total decoder from quotient decoder; Factors and quotient constructions are cited by the compression experiments note.

2. **Descends, Adequate, quotientStep, adequate_iff_quotient** — file `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean`. Authors: not stated. Year: not stated. DOI/arXiv: not stated. Status: unverified. Why it matters: the packet uses `Descends` and `quotientStep` in the counterexample “a total decoder is not a quotient decoder”.

3. **Append obstruction and `no_partition_append_decoder`** — file `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean`. Authors: not stated. Year: not stated. DOI/arXiv: not stated. Status: unverified. Why it matters: the packet says the append obstruction is not a reason to delete `combine_normalizeColumn`.

4. **SameProfile by cross-multiplication, without division** — file `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`. Authors: not stated. Year: not stated. DOI/arXiv: not stated. Status: unverified. Why it matters: the compression note says this file does not state a gcd-1 primitive representative and is not an IRNF instance.

5. **CyclePeriod** — file `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`. Authors: not stated. Year: not stated. DOI/arXiv: not stated. Status: unverified. Why it matters: `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` but does not mention `FiniteCochain`.

6. **Pilot note `fm/aleph_ir/pilot/Aleph_IR_NF.md`**: 12 definitional equalities recompiled, of which body matching misses 7. Status: unverified (note's counts; not recomputed).

7. **External starting points** (equality saturation, e-graphs, typed anti-unification, proof compression, library learning, dependent-type intermediate languages, proof-producing rewriting, minimum description length, partition refinement, behavioral equivalence, abstract interpretation, counterexample-guided abstraction refinement, algebraic specifications, grammar compression, categorical presentations; LeanDojo and `egg`). Status: unverified / not adopted.

## D.3 Comparison against Aleph

Keep:

- `canon_module`, `module_components`, `dependency_fingerprint` in `fm/aleph_ir/aleph_ir/inventory.py`: structured module identity; `dependency_fingerprint` = `H(dep-fp/v1, source digest, sorted child fingerprints)`; completeness is `closure_status`, not a bit in the digest.
- `DeclRecord`, `exact_key`, `type_key` in `fm/aleph_ir/aleph_ir/ir.py`: record structure with de Bruijn trees; binder names erased from trees, kept in binder lists.
- `bucket_pairs` in `fm/aleph_ir/aleph_ir/detect.py` (with `max_pairs_per_bucket`): the emission cap bounds emission only, not the combinations loop.
- `anti_unify` in `fm/aleph_ir/aleph_ir/generalize.py`.
- `pack_records`, `unpack_records`, `verify_archive`, `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` in `fm/aleph_ir/aleph_ir/production.py`.
- Entry: `fm/aleph_ir/ballc.py` calls `aleph_ir.ball.main`.
- Ball normal form name `AlephIR.BallNormalForm` (`production.py`, `NORMAL_FORM`).
- `budget_exhausted`: `DEFAULT_RUNTIME_BUDGET_S` is 6 hours from the start of the run; no calendar deadline in `production.py`.
- `resume_reuse_decision`: accept only when all four stored digests equal the current digests.
- `verification_report`: `digest_only` is byte integrity without the other three checks; `full_verification` requires all four checks; `independent_process` is not `independent_implementation`.
- `package_ownership`: reads `lakefile.toml` or `lakefile.lean` and `lean-toolchain` from the source directory upward; an absent lakefile leaves the package empty; it does not write the name Aleph.
- `classify_shards`: refuses a selected module whose JSONL is missing or whose bytes do not match `artifact_digest`.
- `_save_state`: writes a temporary file and replaces `run_state.json`; a file that is not valid JSON, or that lacks `checkpoint: complete`, is not resumed.

Missing:

- Indexed or bounded retrieval for candidate pairs: `detect.py` line 631 walks `itertools.combinations` inside a bucket; the emission cap (`max_pairs_per_bucket`) bounds emission, not the combinations loop. A type bucket of n declarations has n(n-1)/2 potential pairs.
- A permanent mathematical store: raw JSONL is the current export, not a permanent mathematical store.
- Verified mathematical equivalences (baseline: 0).
- A bound local contract evaluator for the normal-form contracts (IRNF header comment says none is supplied; `BqnfValidator::evaluate` returns `Unsupported` for MAX and MIN aggregates).
- Independent implementation (`independent_process` is not `independent_implementation`).
- Toolchain isolation beyond package identity: much of `fm/lean/Aleph` may have no lakefile beside the file; empty package is an honest absence.

What would duplicate an existing function:

- Do not add a second copy of inventory, index, or Ball functions. A proposal should say which function it would call, and which obligation that function does not discharge.
- For example, an indexed retrieval would call `bucket_pairs` (or the detect.py grouping) but `bucket_pairs` with `max_pairs_per_bucket` only bounds emission; the combinations loop still enumerates. So indexed retrieval is a new function; it must not pretend exhaustive search.

## D.4 Mathematics

Definitions (unexecuted):

- Dependency fingerprint: `dep-fp = H(dep-fp/v1, source digest, sorted child fingerprints)`. Completeness is `closure_status`, not a bit in the digest.
- Three claims:
  1. `P_i = G[sigma_i]`: proof-term compression, if every `P_i` reconstructs.
  2. `T_i = F[theta_i]`: many theorems are instances of one law.
  3. `N(x) = N(y)` while `q(x) != q(y)`: `N` erases a distinction `q` still needs; that pair is an obstruction witness, not successful compression.
- Ball normal form: `pack_records` keeps the smallest encoding that unpacks to the same canonical records.
- Normal-form contracts:
  - pdnf: excludes an asserted difference that carries no witness or no consequence.
  - irnf: protected skeleton lists carrier, primitive weights, total mass, gcd factor; erased structure lists arbitrary positive scalar multiples and floating-point approximations.
  - bqnf: non-claims: does not authorize policy use, does not prove transport of compiled shapes, does not guarantee multi-master consistency; MIN and MAX are not given the additive repair licence stated for SUM, COUNT, AVG.

Unexecuted formula: “If every `P_i` reconstructs under `G[sigma_i]`, then `P_i` is proof-term compressed.” (Not executed; definition from the packet.)

Unexecuted theorem statement: “Digest agreement is not reconstruction, kernel replay, or mathematical equivalence.”

Counterexamples (from the packet; not executed by me):

- A total decoder is not a quotient decoder. `Descends` is `Factors` of `p` and `p ∘ t`. `quotientStep` is an endomorphism of `Image p`.
- `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`; it does not mention `FiniteCochain`.
- `N(x) = N(y)` while `q(x) != q(y)` is an obstruction witness.

## D.5 Positive example

Reported by the packet (not executed by me): “A fresh check at this revision, on one synthetic declaration, not on those 172 declarations: `python ballc.py run` twice packed the same archive bytes, and `unpack` reproduced the input record.”

Concrete example: Let `d` be a synthetic declaration. Run `python ballc.py run` twice on `d`; both runs produce identical archive bytes (deterministic packing). Then `unpack` reproduces the input record exactly. This shows pack/unpack round-trip and determinism via `pack_records` and `unpack_records` in `fm/aleph_ir/aleph_ir/production.py`. It does not show mathematical equivalence. The four-module Ball account (172 declarations, raw 567,793 bytes, packed 284,716 bytes, storage reduction 49.85%, record reconstruction reported exact) is from the baseline, not re-measured.

## D.6 Negative example

Counterexample: “A packed archive can round-trip records and still have no mathematical equivalence.” The assumption that fails is “round-trip (unpack reproduces the input record) implies mathematical equivalence.” Also, `search` in the production payload sets `verified_pairs` to 0.

## D.7 Bounded experiment

Experiment: **Indexed retrieval for candidate pairs without enumerating all combinations.**

Inputs: a corpus (or synthetic set) with declarations grouped into buckets by type; each declaration has a dependency fingerprint (from `dependency_fingerprint`) and package identity (from `package_ownership`). Ground truth: for a bucket of n declarations, the set of pairs is all n(n-1)/2 combinations (as `detect.py` line 631 does), but emission is capped by `max_pairs_per_bucket`.

Algorithm:

1. Build an index: for each bucket, map from dependency fingerprint (and package identity) to list of declaration records.
2. For retrieval, given a query declaration, retrieve candidate pairs by looking up declarations with matching dependency fingerprint or same package, rather than enumerating all combinations.
3. Bound the number of retrieved pairs by a budget (e.g., `max_pairs_per_bucket`).

Expected outputs: retrieved pairs are a subset of the true combination pairs (no false positives), and the number of retrieved pairs is bounded by the cap; the index does not claim exhaustiveness.

How to check: compare retrieved set against the set of pairs from `itertools.combinations` for small buckets (n small) to verify subset property; for large buckets, check that retrieved pairs are within the bucket and respect the cap.

Success: index returns only valid pairs (each pair is a combination of two distinct declarations in the same bucket) and respects the emission cap; for small buckets, the index returns all pairs that the cap would allow (or a deterministic subset) without enumerating all combinations.

Failure: index returns a pair not in the bucket, or misses a pair that the cap would have emitted, or the index’s bound is exceeded.

Resource bound: peak memory budget (to measure), e.g., linear in number of declarations rather than O(n^2); disk for index; no claim of exhaustive search.

## D.8 Recommendations

Label each recommendation.

- **continue existing implementation**: the mechanical pipeline — extraction, JSONL export, Ball packing, unpack, digest-based resume (`resume_reuse_decision`, `_save_state`), package identity (`package_ownership`), `classify_shards`. Rationale: it round-trips records and is already repaired.
- **repair existing implementation**: candidate pair generation in `detect.py` (line 631 combinations loop) — replace/augment with indexed or bounded retrieval that uses `dependency_fingerprint` and package identity, without pretending exhaustiveness. This is the modification in one particular respect.
- **prototype an alternative**: indexed retrieval for candidate pairs (as in D.7), and possibly a normal-form contract evaluator (but note IRNF has no bound local contract evaluator supplied; `BqnfValidator::evaluate` returns `Unsupported` for MAX and MIN aggregates).
- **investigate a mathematical obstruction**: the three-claim distinction; test whether `P_i` reconstruction, `T_i` law instances, and `N(x)=N(y)` with `q(x)!=q(y)` can be separated; specifically the total decoder vs quotient decoder, `finSum_eq_period` vs `FiniteCochain`, append obstruction.
- **defer pending evidence**: corpus-scale claims about the 190,773 Math files; the conjectural generating system `B = (G, Theta, C, R)`; C0 subtree sharing evidence for C4; normal-form contract satisfaction; the 49.85% storage reduction (not re-measured).
- **reject**: adding a second copy of inventory, index, or Ball functions; treating digest agreement or record reconstruction as mathematical equivalence; treating a name match (e.g., “BallNormalForm”) as contract satisfaction; treating `independent_process` as `independent_implementation`.

### Stage design (S0–S4)

Stages of about 100, 1,000, 10,000, 50,000, and 200,000 source files. For each: peak memory, disk, compilation, extraction, retrieval, verification, failure recovery, a discovery metric, an acceptance criterion, and a stop condition. Numbers are budgets a later run would have to measure, not measurements.

**Stage S0 (~100 source files).**
- Peak memory: budget (to measure).
- Disk: budget (to measure).
- Compilation: 100 source files, each package compiled once; toolchain isolation per package.
- Extraction: 100 source files; declarations extracted (to measure).
- Retrieval: candidate pairs bounded by emission cap; discovery metric: number of buckets / packages found.
- Verification: digest agreement via `classify_shards`; record reconstruction via `unpack_records` for packed archives; no kernel replay or mathematical equivalence (none measured).
- Failure recovery: checkpoint per file; torn checkpoint not resumed; shard digest mismatch → refuse.
- Acceptance criterion: all 100 files assigned to a package (or empty package recorded); no digest mismatch; resume works for interrupted run.
- Stop condition: all 100 files processed or budget exhausted.

**Stage S1 (~1,000 source files).** Same metric structure, with budgets scaled to ~1,000 files (peak memory, disk: budget to measure).

**Stage S2 (~10,000 source files).** Same metric structure, with budgets scaled to ~10,000 files (peak memory, disk: budget to measure).

**Stage S3 (~50,000 source files).** Same metric structure, with budgets scaled to ~50,000 files (peak memory, disk: budget to measure).

**Stage S4 (~200,000 source files).** Same metric structure, with budgets scaled to ~200,000 files (peak memory, disk: budget to measure).

## D.9 Claim classification

No item is labeled PROVED, CHECKED, or MEASURED because I have no execution and have not opened the referenced files. Labels used: CONJECTURED or UNRESOLVED.

- The baseline figures (544 exported, 45,527 declarations, 18,180 theorem bodies, ~1.48 GB JSONL, 0 verified equivalences, 190,773 Math files awaiting): UNRESOLVED (packet reports PR 1390 baseline; not re-run, not measured by me).
- The four-module Ball account (172 declarations, 567,793 raw bytes, 284,716 packed bytes, 49.85% reduction, exact record reconstruction): UNRESOLVED (reported; not re-measured).
- The fresh check (pack twice → same archive bytes; unpack reproduces input record; missing input and demo record exit 2; `verify --digest-only` exits 2 with `full_verification` false): UNRESOLVED (reported in packet; not executed by me).
- The pilot note counts (12 definitional equalities recompiled, 7 missed by body matching): UNRESOLVED (note's counts; not recomputed).
- The Lean declarations (Factors, Descends, Adequate, quotientStep, adequate_iff_quotient, append obstruction, `no_partition_append_decoder`, SameProfile, CyclePeriod): UNRESOLVED (Lean files not opened; packet reports them as present).
- The three-claim distinction (`P_i = G[sigma_i]`, `T_i = F[theta_i]`, `N(x)=N(y)` with `q(x)!=q(y)`): UNRESOLVED (definitions from packet; not verified).
- The normal-form contract statuses (pdnf: established/draft/executable; irnf: established/draft/absent; bqnf: proposed/draft/absent): UNRESOLVED (YAML not opened).
- The counterexamples (total decoder not quotient decoder; `finSum_eq_period` vs `FiniteCochain`; append obstruction; empty source vs total decoder): UNRESOLVED (note; not proved by me).

Non-claims (not asserted as theorems):

- Digest agreement is not reconstruction, kernel replay, or mathematical equivalence.
- `independent_process` is not `independent_implementation`.
- A name match is not contract satisfaction.
- MIN and MAX are not given the additive repair licence stated for SUM, COUNT, AVG.
- The 49.85% storage reduction is not re-measured here.
- The 12 definitional equalities / 7 missed by body matching are the note’s counts, not recomputed.