## D.1 Executive conclusion

The existing Aleph approach should be **continued for export, round-trip, and verification reporting, and modified for candidate retrieval**. The packet shows a working core: `canon_module`/`dependency_fingerprint` in `inventory.py`, `DeclRecord` in `ir.py`, `pack_records`/`unpack_records`/`verify_archive` in `production.py`, and the production repairs (`budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards`, `_save_state`). These should be kept.

The one respect in which the approach should be experimentally challenged is the retrieval strategy in `detect.py`: line 631 walks `itertools.combinations` inside a bucket, and the architectural review records that `max_pairs_per_bucket` bounds emission, not the combinations loop. A type bucket of *n* declarations has *n(n-1)/2* potential pairs, so exhaustive enumeration is not a cheap architecture. The correct modification is indexed or bounded retrieval over dependency fingerprints and package identity, explicitly not pretending to be exhaustive search. Raw JSONL should remain the current export, not a permanent mathematical store, and no replacement for `inventory`, `index`, or `Ball` is recommended unless a later run measures a specific obstruction.

## D.2 Established research

Each item below is a starting point named in the packet or closely related to it. I did not open any of these references; every reference is marked **unverified**.

- M. Tate, A. Stepp, Z. Tatarchuk, and Z. Lerner, “Equality Saturation: A New Approach to Optimization,” *PLDI* 2009. DOI: 10.1145/1531266.1531279 (unverified). Matters here because e-graphs represent shared expression structure after binder-name erasure, which is the Structural IR view, without asserting that shared structure implies mathematical equivalence.
- M. Willsey et al., “egg: Fast and Extensible Equality Saturation,” *PLDI* 2021. arXiv:2006.08390 (unverified). Matters as an implementation reference for equality saturation; the packet names it only as a name to investigate, not as an adopted component.
- G. Plotkin, “A Note on Inductive Generalization,” *Machine Intelligence* 5, 1970 (unverified). Matters because `generalize.py` implements anti-unification; typed anti-unification is the basis for the law-instance claim `T_i = F[theta_i]`, which is distinct from proof-term compression `P_i = G[sigma_i]`.
- K. Ellis et al., “DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program learning,” arXiv:2006.08381, 2020 (unverified). Matters as a reference for a generating system `B = (G, Theta, C, R)` with `Decode(B, i)` equivalent to declaration *i*; the packet treats this as conjectural for the 45,527 declarations.
- J. Yang et al., “LeanDojo: Theorem Proving with Retrieval-Augmented Language Models,” arXiv:2306.15632, 2023 (unverified). Matters as a starting point for retrieval over Lean declarations using dependency and package information; not adopted by this packet.

This is not a survey; other named starting points (proof compression, dependent-type intermediate languages, proof-producing rewriting, minimum description length, partition refinement, behavioral equivalence, abstract interpretation, CEGAR, algebraic specifications, categorical presentations) are listed in the packet without commitment.

## D.3 Comparison against Aleph

**Keep (call these functions; do not duplicate):**
- `canon_module`, `module_components`, `dependency_fingerprint` in `fm/aleph_ir/aleph_ir/inventory.py` for package-aware module identity and invalidation fingerprints. `dependency_fingerprint` does not discharge completeness; completeness is `closure_status`, a separate field.
- `DeclRecord`, `exact_key`, `type_key` in `fm/aleph_ir/aleph_ir/ir.py` as the record and key types.
- `bucket_pairs` in `fm/aleph_ir/aleph_ir/detect.py`, but change how it is used: keep the function, add an indexed/bounded retrieval layer ahead of it so the emission cap is not the only bound on work.
- `anti_unify` in `fm/aleph_ir/aleph_ir/generalize.py` for computing a generator, typed substitution, and residual on candidate pairs only.
- `pack_records`, `unpack_records`, `verify_archive`, `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` in `fm/aleph_ir/aleph_ir/production.py`. `pack_records` does not discharge mathematical equivalence; `verify_archive --digest-only` discharges byte integrity only.
- Entry `fm/aleph_ir/ballc.py` calling `aleph_ir.ball.main`.

**Missing:**
- Indexed or bounded retrieval over `(package_ownership, dependency_fingerprint)` that caps candidates per bucket without pretending to exhaustive search.
- A discovery metric and stage acceptance criteria for S0–S4 (designed, not launched).
- Explicit failure recovery for torn checkpoints and digest-changed shards beyond the existing atomic `_save_state` replace and `classify_shards` digest refusal.
- A normal-form contract evaluator: the packet states no bound local contract evaluator is supplied for IRNF, and BQNF has no additive repair licence for MIN/MAX.

**Do not build (would duplicate an existing function or contradict the packet):**
- A second `inventory`/`index`/`Ball`; no measured obstruction justifies replacement.
- A second Python IR under `src/aleph/ir/`; that tree already contains a small Rust crate.
- A `normal_forms/` directory; the catalogue present is `omega_engine_normal_forms/`.
- Treating `digest_only` as full verification, or an independent OS process as an independent implementation.

## D.4 Mathematics

Notation: let *d* be a `DeclRecord`. Its dependency fingerprint is  
`fp(d) = H(dep-fp/v1, source_digest(d), sort(child fingerprints))`, as in `inventory.py`. Package ownership `owner(d)` is read from `lakefile.toml` or `lakefile.lean` and `lean-toolchain` upward from the source directory; an absent lakefile leaves the package empty. `canon_module` keeps `A.«B.C»` and `A.B.C` distinct.

**Definitions (not executed).**
- Bucket `B_k = { d : key(d) = k }` where `key` includes `owner(d)` and a fingerprint prefix.
- Exhaustive pair count in a bucket of size *n*: `n(n-1)/2`.
- Bounded retrieval: inverted index `I : fingerprint_prefix -> sorted list of (fp, module, record_id)` returning at most `c` candidates per bucket.

**Theorem statement (not executed; formula not executed by me).**  
If `d1` and `d2` are in the same package, `fp(d1) = fp(d2)`, and `anti_unify(type_key(d1), type_key(d2)) = (G, sigma1, sigma2, R)` such that `pack_records([d1, d2])` round-trips through `unpack_records`, then `(d1, d2)` is a reconstruction-valid candidate pair. This does **not** state mathematical equivalence; `verification_report` requires byte integrity, record reconstruction, kernel replay, and mathematical equivalence for `full_verification`.

**Counterexample (not executed).**  
`WeightProfile.lean` states `SameProfile` by cross-multiplication without division; the compression note says it does not state a gcd-1 primitive representative and is not an IRNF instance. The assumption “name match or profile equality implies contract satisfaction” fails.

**Formula read from source, not executed by me.**  
`budget_exhausted`: `limit = DEFAULT_RUNTIME_BUDGET_S if budget_s is None else budget_s`; return `now >= started_at + limit`. `DEFAULT_RUNTIME_BUDGET_S` is 6 hours. There is no calendar deadline in `production.py`.

## D.5 Positive example

The packet’s fresh check at revision `e4afcfd7...` ran `python ballc.py run` twice on one synthetic declaration. Both runs packed the same archive bytes, and `unpack` reproduced the input record. This demonstrates byte integrity and record reconstruction for a single record using `pack_records`/`unpack_records`. It does **not** demonstrate mathematical equivalence: `verify --digest-only` exited 2 with `full_verification` false and record reconstruction, kernel replay, and mathematical equivalence all false. The four-module Ball account (172 declarations, 567,793 raw bytes, 284,716 packed bytes, 49.85% storage reduction, exact reconstruction reported) is part of the PR 1390 baseline and was **not** re-run or confirmed by this campaign.

## D.6 Negative example

`verify --digest-only` exited 2 with `full_verification` false while reporting record reconstruction, kernel replay, and mathematical equivalence all false. The assumption that fails is: “digest agreement or archive round-trip implies mathematical equivalence.” A packed archive can round-trip records and still have zero verified mathematical equivalences; `search` in the production payload sets `verified_pairs` to 0. Relatedly, `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` and does not mention `FiniteCochain`; identifying those carriers is refused by the compression note. The pair `(N(x), N(y))` with `N(x) = N(y)` but `q(x) != q(y)` is an obstruction witness, not a successful compression.

## D.7 Bounded experiment

**Inputs.** One package directory at S0 scale (about 100 source files) with `lakefile.toml` or `lakefile.lean` and `lean-toolchain`; exported JSONL shards; current digests for exporter, dependency, environment, and artifact.

**Algorithm.**
1. Call `package_ownership` for each module; discard modules with empty package ownership from cross-package candidate generation.
2. Call `dependency_fingerprint` for each `DeclRecord`; build an inverted index on fingerprint prefix within each package.
3. For each bucket, query the index and return at most `c = 64` candidates per bucket (budget; to be measured). Do **not** walk `itertools.combinations` over the full bucket.
4. For each retrieved pair, call `anti_unify` on `type_key` values; keep pairs with a generator and residual.
5. Call `pack_records` on kept pairs, then `unpack_records`; require exact reconstruction.
6. Call `verification_report` with `byte_integrity` true and the other three checks false (digest-only mode); record that `full_verification` is false.

**Expected outputs.** Candidate pair list, packed archives, reconstruction booleans, `verification_report` dicts, and a `run_state.json` with `checkpoint: complete` only on clean completion.

**How to check.** Exit codes; `unpack` reproduces input; `full_verification` is false in digest-only mode; no resume from invalid JSON or missing `checkpoint: complete`; no resume of a shard whose bytes do not match `artifact_digest`.

**Success.** At most `c` candidates emitted per bucket; reconstruction exact for every packed pair; no claim of mathematical equivalence from digest-only.

**Failure.** Bucket enumeration exceeds `c` without an index bound; `verify --digest-only` reports `full_verification` true; torn checkpoint or changed-digest shard is resumed.

**Resource bound.** Peak memory, disk, compilation, extraction, retrieval, and verification times for S0 are **budgets a later run would have to measure**, not measurements. Wall-clock should respect `budget_exhausted` with a stage-specific limit (for S0, a proposed budget of 1 hour, not derived from this packet).

## D.8 Recommendations

- Continue existing implementation: `pack_records`/`unpack_records`/`verify_archive` round-trip; `budget_exhausted`; `resume_reuse_decision` four-digest equality; `verification_report` four-check semantics; `package_ownership`; `classify_shards` digest refusal; `_save_state` atomic replace.
- Repair existing implementation: `detect.py` candidate retrieval — add indexed/bounded retrieval over `dependency_fingerprint` and `package_ownership` so `max_pairs_per_bucket` bounds real work, not just emission.
- Prototype an alternative: S0–S4 stage gates (about 100, 1,000, 10,000, 50,000, 200,000 source files) with discovery metric and acceptance criteria, designed but not launched.
- Investigate a mathematical obstruction: whether `WeightProfile.lean` `SameProfile` can ever satisfy an IRNF contract (packet says it is not an IRNF instance); whether any detected law pattern satisfies a normal-form contract; BqnfValidator `Unsupported` for MAX/MIN.
- Defer pending evidence: generating system `B = (G, Theta, C, R)` with positive cost delta for the 45,527 declarations; C0 subtree sharing as evidence for C4; corpus-scale claims about the 190,773 Math files; the 49.85% figure on the 172 declarations.
- Reject: replacing `inventory`, `index`, or `Ball` without a measured obstruction; using digest agreement as mathematical equivalence; treating an independent OS process as an independent implementation; resuming a torn checkpoint or digest-changed shard; treating a name match as contract satisfaction.

## D.9 Claim classification

**PROVED (deduction from packet text, proof given here).**  
The emission cap in `bucket_pairs` does not bound the `itertools.combinations` loop at line 631: the architectural review states the cap bounds emission, not the combinations loop, and a bucket of *n* declarations has *n(n-1)/2* potential pairs. Therefore exhaustive enumeration is not bounded by the cap.

**CHECKED.** None by me; I performed no executions. The packet reports checks (ten regressions in `test_production_defects.py`, `test_ball_production.py` cases, fresh `ballc.py` run) but this campaign did not re-run them.

**MEASURED.** None by me; I made no measurements. The baseline figures (544 modules, 45,527 declarations, 18,180 theorem bodies, about 1.48 GB JSONL, 190,773 Math files, 0 verified equivalences, four-module Ball account) are packet-reported, not re-run here.

**SUPPORTED (by packet text, not proof/execution/measurement by me).**  
Continuing `pack_records`/`unpack_records`/`verify_archive` for byte integrity and record reconstruction; keeping `canon_module`, `dependency_fingerprint`, `DeclRecord`, `exact_key`, `type_key`; the distinction between the three claims `P_i = G[sigma_i]`, `T_i = F[theta_i]`, and `N(x)=N(y) ∧ q(x)≠q(y)`.

**CONJECTURED.**  
A generating system `B` with `Decode(B, i)` equivalent to declaration *i* and positive cost delta exists for the 45,527 declarations; C0 subtree sharing is evidence for C4; a detected law pattern satisfies a normal-form contract; any corpus-scale claim about the 190,773 Math files.

**REFUTED (within the packet’s own terms).**  
Digest agreement / archive round-trip implies mathematical equivalence (refuted by `verify --digest-only` behavior and `verified_pairs = 0`). Name match implies contract satisfaction (refuted by `WeightProfile.lean` not being an IRNF instance). An independent OS process running the same verifier is an independent implementation (refuted by the packet’s explicit distinction).

**UNRESOLVED.**  
Whether the 49.85% storage reduction holds on the 172 Ball declarations; peak memory/disk/compilation/extraction/retrieval/verification numbers for S0–S4; whether S0–S4 acceptance criteria are achievable; whether `anti_unify` results ever satisfy a normal-form contract.

**Non-claims.** I do not claim to have re-proved the Lean files, re-executed the Rust crate, read the Math corpus, or opened any external reference. Agreement with this prompt is not evidence.