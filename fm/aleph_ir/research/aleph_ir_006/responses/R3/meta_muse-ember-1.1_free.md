## D.1 Executive conclusion

Equivalence in Aleph IR must be represented as a *stated, checked relation on a stated carrier, relative to a stated protected question*, not as an e-graph class, a hash bucket, or a detected pattern. The existing pipeline already has the right separation in embryo: `DeclRecord` trees with binder names erased to lists, `anti_unify` for candidate generators, `pack_records`/`unpack_records` for reconstruction, and `verification_report` distinguishing byte integrity, record reconstruction, kernel replay, and mathematical equivalence. What is missing is an Equivalence IR object that carries: the equivalence, its proof-producing checker, the protected skeleton it must preserve, the structure it erases, and the obstruction class of pairs it must *not* merge.

Recommendation in one respect: **continue the existing structural/reconstruction pipeline, but experimentally challenge and modify the equivalence layer** — do not adopt equality saturation as a merging engine over elaborated records until each rewrite is proof-producing, dependent-type-aware, and indexed by a protected question. A detected law pattern, a shared subtree, or a `SameProfile` match does not satisfy a normal-form contract in `omega_engine_normal_forms/`.

## D.2 Established research

All references below are marked **unverified** in this call: I did not open them here, per instructions. They are starting points, not commitments, and none is adopted by the packet.

1. **"Fast Congruence Closure and Extensions" — Nelson & Oppen, 1979. DOI:10.1145/357062.357071 — unverified.**
   Congruence closure merges terms forced equal by congruence and equality axioms. Matters here because naive congruence is unsound for dependent families: from `a = b` one cannot form `f a = f b` without a motive and transport when the type of `f a` depends on `a`. An e-graph that merges classes without that motive is mathematically invalid in dependent type theory, however sound it is for first-order terms.

2. **"egg: Fast and Flexible Equality Saturation" — Willsey et al., 2021. arXiv:2104.00059 — unverified.**
   Equality saturation delays choices by keeping equivalence classes and extracting a cheapest representative later. Matters here because extraction is exactly where Aleph would collapse a distinction: the cheapest representative under a cost model need not preserve a protected question `q`, universes, or binder structure. Saturation is a candidate *generator*; it is not a proof of equivalence, and extraction is not reconstruction.

3. **"The Lean 4 Theorem Prover and Programming Language" — Moura & Ullrich, 2021. arXiv:2103.14030 — unverified.**
   Relevant for the definitional/propositional distinction and proof irrelevance in Lean: proofs of the same `Prop` are definitionally irrelevant for kernel checking, but terms, types, and data are not; definitional equality is checked by the kernel, propositional equality requires a proof term. Matters here because merging proof terms may be kernel-safe while merging the *types or data they inhabit* is not, and a propositional rewrite used as if definitional will fail kernel replay.

4. **"Typed Anti-Unification" literature / anti-unification for dependent types — general area, no single opened source — unverified.**
   Anti-unification computes a least general generalization `G` with substitutions `sigma_i`. Matters here because `generalize.py:anti_unify` operates on trees with de Bruijn variables and erased binder names; a typed version must also generalize types, universe levels, and binder dependencies, or the residual `G[sigma_i]` will not typecheck. Untyped anti-unification success is not evidence for claim (2) `T_i = F[theta_i]` in the packet.

No survey is offered; each item is cited only for the specific failure mode it exposes in a dependent, binder-aware setting.

## D.3 Comparison against Aleph

**Keep.** `canon_module`/`module_components` in `inventory.py` (keeping `A.«B.C»` distinct from `A.B.C`), `dependency_fingerprint` as an invalidation fingerprint only (completeness is `closure_status`, not a bit in the digest), `DeclRecord`/`exact_key`/`type_key` in `ir.py` with de Bruijn trees and binder lists kept separate, `anti_unify` in `generalize.py` as a candidate generator, and `pack_records`/`unpack_records`/`verify_archive` in `production.py`/`ball.py` for the reconstruction claim `P_i = G[sigma_i]`. Keep `verification_report`'s four-way distinction and the rule that `independent_process` is not `independent_implementation`. Keep `budget_exhausted`, `resume_reuse_decision`, `package_ownership`, and `classify_shards` as engineering repairs, not theorems.

**Missing.** (a) An Equivalence IR record: carrier, stated equivalence, checker, protected skeleton, erased structure, obstruction class. Nothing in `detect.py`/`generalize.py` currently emits that; `bucket_pairs` emits candidate pairs and `search` sets `verified_pairs` to 0. (b) Proof-producing rewrites: a rewrite step must emit a Lean-checkable equality proof (or a definitional-equality justification), not just a merged class. (c) Universe and motive annotations on any congruence step. (d) A protected-question index `q` so that "equivalent" is always "equivalent for `q`". (e) A bound on the `itertools.combinations` loop at `detect.py:631` — `max_pairs_per_bucket` caps emission, not enumeration, per the architectural review quoted in the packet.

**Would duplicate.** A second normal-form catalogue (the catalogue is `omega_engine_normal_forms/`, schema `smplx.nf.contract.index.v0`); a second IR under `src/aleph/ir/` (that is a small Rust crate at this revision, not a Python IR); a second packing format duplicating `pack_records`; a second module-identity scheme duplicating `canon_module`. Any proposal should name the existing function it calls and the obligation that function does *not* discharge — e.g. `anti_unify` does not discharge typed reconstruction, and `pack_records` round-trip does not discharge mathematical equivalence.

**The three contracts, on paper.** Statuses copied from the packet: Primitive Difference Normal Form `nf.derivation.pdnf` — `theory_status: established`, `contract_status: draft`, `verification_status: executable`; Integer Ray Normal Form `nf.derivation.irnf` — `established`/`draft`/`absent`, no bound local evaluator, protected skeleton = carrier, primitive weights, total mass, gcd factor, erased = arbitrary positive scalar multiples and floating-point approximations; Boundary-Quotient Normal Form `nf.change.bqnf` — `proposed`/`draft`/`absent`, non-claims include no policy authorization, no proven transport of compiled shapes, no multi-master consistency guarantee, and no additive repair licence for MIN/MAX.

Could existing elaborated records even *present* a candidate?

- **PDNF:** Possibly presentable. A `DeclRecord` pair whose types/bodies differ by an asserted difference with no witness could be exhibited syntactically. Missing obligation: a proof that the difference carries no witness *and* no consequence under the contract's stated consequence relation — that is a semantic/proof obligation, not a tree-difference observation. `verification_status: executable` does not make a detected difference a satisfied contract.
- **IRNF:** Not presentable as an instance from current records alone. Records store trees over nat/string/etc.; they do not carry the protected skeleton fields (primitive weights, total mass, gcd factor) as checked data, and there is no bound evaluator. `WeightProfile.lean`'s `SameProfile` by cross-multiplication is explicitly *not* an IRNF instance per the packet: it states no gcd-1 primitive representative. Missing obligation: construction of the primitive representative (divide by gcd, prove gcd 1) and proof that scalar multiples map to it while total mass and gcd factor are preserved as protected data — i.e. reconstruction of the erased scalar, not just its erasure.
- **BQNF:** Not presentable as a satisfied contract. Records do not carry boundary/quotient transport data, and the contract is `proposed` with `verification_status: absent`; the review's reading that `BqnfValidator::evaluate` returns `Unsupported` for MAX/MIN is not re-executed here. Missing obligation: a transport proof for compiled shapes across the boundary quotient, plus the stated non-claims discharged or explicitly scoped out. A detected boundary pattern is at most a candidate.

In all three cases: protected skeleton = what `N` must preserve; erased structure = what `N` may identify; reconstruction = a decoder from `N(x)` plus residual data back to `x` (up to the stated equivalence); obstruction class = pairs with `N(x)=N(y)` but `q(x)!=q(y)`, which must be reported, not merged silently.

## D.4 Mathematics

Definitions (stated here, not executed):

- Let `X` be a carrier of elaborated records, `q : X -> Q` a protected question, `N : X -> Y` a normal-form map, `~` an equivalence on `X` with a checker.
- `N` is **q-sound** iff `N(x)=N(y)` implies `q(x)=q(y)`. It is **reconstructive** iff there is a decoder `D` and residual `r(x)` with `D(N(x), r(x)) = x` (exactly, for claim (1); up to `~`, for a quotient claim).
- An **obstruction witness** is a pair with `N(x)=N(y)` and `q(x)!=q(y)`. Its existence refutes q-soundness of `N`.

Theorem (proved here, on paper). *If `N` is q-sound and reconstructive with residual `r`, then `r` must determine `q` on each fiber of `N`: for `N(x)=N(y)`, `q(x)!=q(y)` implies `r(x)!=r(y)`.*

Proof. Suppose `N(x)=N(y)` and `r(x)=r(y)`. Then `D(N(x),r(x)) = D(N(y),r(y))`, so `x=y` by reconstructivity, hence `q(x)=q(y)`, contradiction. Therefore distinct `q`-values on a fiber force distinct residuals. ∎

Corollary. Erasing structure that carries `q` without putting it in the residual makes reconstruction of the `q`-distinction impossible, regardless of compression ratio. This is a proof about the definitions above; it is not a measurement on the corpus, and no Lean development is emitted.

Counterexample to naive congruence in dependent types (formula stated, not executed). Let `P : Nat -> Type`, `a b : Nat`, `h : a = b`, `x : P a`. Congruence would merge `x` with a term of type `P b`; but `x` has no type `P b` until transported along `h` via a motive `fun n => P n`. Merging the classes without the transport proof identifies terms of different types. The missing obligation is exactly the motive/transport term, which an untyped e-graph does not carry.

## D.5 Positive example

`fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean`: `Descends`, `Adequate`, `quotientStep`, and `adequate_iff_quotient`. Per the packet, `Descends` is `Factors` of `p` and `p ∘ t`, and `quotientStep` is an endomorphism of `Image p`; the compression-experiments note distinguishes a total decoder, a quotient endomorphism, and mere fiber constancy. This is the right shape for Equivalence IR: the equivalence is stated (`Factors` through `p`), the quotient map is explicit, and adequacy is a theorem (`adequate_iff_quotient`) rather than a detected pattern. A proposal here would *use* protected skeleton = the quotient `Image p` structure, erased structure = the fiber choice, reconstruction = `quotientStep` on the image, obstruction class = transformations that do not descend. It would call no new catalogue; it would cite the existing Lean declaration and require any IR-level rewrite to produce the corresponding `Factors` proof. Note the packet's warning: replacing `Descends` with `adequate_iff_quotient` is a different statement — the positive example works only if that distinction is kept.

## D.6 Negative example

Merging by `SameProfile` as if it were IRNF. `WeightProfile.lean` (`0.4.4.0.143`) states `SameProfile` by cross-multiplication, without division, and does not state a gcd-1 primitive representative; the packet says it is not an IRNF instance. Take weight vectors `x=(2,4)` and `y=(1,2)`: cross-multiplication gives `SameProfile x y`, but `gcd(x)=2 != 1=gcd(y)` and total mass differs. If the protected question `q` is the gcd factor (in IRNF's protected skeleton), then `N(x)=N(y)` while `q(x)!=q(y)`: an obstruction witness. **Assumption that fails:** that proportionality (erased structure: arbitrary positive scalar multiples) may be erased while gcd factor and total mass remain protected — unless the scalar is retained in the residual, per the theorem in D.4. A second witness of the same shape from the packet: `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` and does not mention `FiniteCochain`; identifying those carriers is refused. Merging them would be an invalid equivalence-class collapse across carriers.

## D.7 Bounded experiment

Not run here; proposed for later, on paper.

- **Inputs:** A small fixture of synthetic `DeclRecord`s (not the 45,527, not the 190,773 Math files): (i) pairs differing only by an unwitnessed difference (PDNF candidates); (ii) integer weight pairs `(2,4)/(1,2)`, `(3,6)/(1,2)`, `(2,4)/(3,6)` (IRNF candidates); (iii) boundary-quotient pairs over SUM/COUNT/AVG and over MAX/MIN (BQNF candidates). Plus the existing `tests/test_production_defects.py` and `tests/test_ball_production.py` fixtures as regression controls.
- **Algorithm:** For each pair, run existing `anti_unify` to get a candidate generator; attempt typed reconstruction via `pack_records`/`unpack_records`; then, separately, attempt the contract-specific obligation: PDNF witness/consequence check, IRNF primitive-representative construction (gcd division + gcd-1 proof), BQNF transport proof. Record which stage fails. No e-graph merging is permitted to mark a pair "equivalent" without a proof-producing step.
- **Expected outputs:** PDNF pairs presentable syntactically, obligation missing; IRNF pairs detected as `SameProfile` but failing primitive-representative reconstruction unless the scalar residual is stored; BQNF SUM/COUNT/AVG pairs presentable as candidates, MAX/MIN pairs expected `Unsupported` per the review's reading (to be re-checked by execution, not assumed).
- **How to check:** `verify_archive` for record reconstruction; kernel replay of any emitted equality proof; `verification_report` with all four checks required for `full_verification` (digest-only must fail, as in the packet's fresh check). Obstruction pairs from D.6 must be reported as obstruction witnesses, not merged.
- **Success:** Every merged pair has a kernel-checked proof and a residual determining `q`; every non-mergeable pair is classified with the named missing obligation. **Failure:** Any pair merged on pattern/digest/`SameProfile` alone, or any MAX/MIN BQNF merge, or reconstruction that loses the gcd/scalar distinction.
- **Resource bound:** Fixture size capped (e.g. ≤ 200 records, ≤ 10^4 candidate pairs) with the `detect.py` combinations loop explicitly bounded by a wall-clock budget via `budget_exhausted` (default 6h is the production bound; the experiment should use a far smaller stated bound, e.g. 10 minutes, and report enumeration count, not just emitted pairs). No corpus run is authorized by this experiment.

## D.8 Recommendations

- **continue existing implementation:** Keep `canon_module`, `dependency_fingerprint`, `DeclRecord` binder discipline, `pack_records`/`unpack_records`, and `verification_report`'s four-way distinction as the substrate for any equivalence work.
- **repair existing implementation:** Bound the `itertools.combinations` enumeration in `detect.py:631` itself (not only emission via `max_pairs_per_bucket`), and report enumeration counts.
- **prototype an alternative:** Prototype a proof-producing, motive-carrying rewrite checker for a *single* stated equivalence (e.g. descent through `p` as in D.5) before any general equality-saturation engine; treat saturation, if tried, as candidate generation only.
- **investigate a mathematical obstruction:** Classify obstruction witnesses per contract — pairs with `N(x)=N(y)`, `q(x)!=q(y)` — starting with the `SameProfile`/gcd witness and the `finSum_eq_period`/`FiniteCochain` carrier refusal; determine for each contract exactly which erased structure must move into the residual.
- **defer pending evidence:** IRNF and BQNF contract satisfaction, and any corpus-scale claim over the 190,773 Math files, pending a bound evaluator and transport proofs respectively.
- **reject:** Reject pattern/digest/`SameProfile`-based merging as contract satisfaction; reject a second catalogue or second IR duplicating `omega_engine_normal_forms/` or `pack_records`; reject treating `independent_process` as `independent_implementation`.

## D.9 Claim classification

- The theorem in D.4 (residual must determine `q` on fibers): **PROVED** — proof given in D.4, about the stated definitions only.
- Dependent congruence requires a motive/transport (D.4 counterexample sketch): **SUPPORTED** — standard dependent-type reasoning stated here; no execution performed.
- PDNF/IRNF/BQNF statuses and the `WeightProfile` non-instance claim: **SUPPORTED** — copied from the packet's reading of the YAML/Lean files at revision `e4afcfd`; not re-read or re-executed in this call.
- That existing records cannot present IRNF/BQNF candidates as satisfied contracts, and the named missing obligations: **CONJECTURED** — argued on paper in D.3/D.7; the bounded experiment that would test it has not been run.
- That `BqnfValidator::evaluate` returns `Unsupported` for MAX/MIN: **UNRESOLVED** — this is the architectural review's reading per the packet; the Rust crate was not re-executed here.
- Corpus figures (939/544/237/158 modules, 45,527 declarations, 49.85% four-module reduction, 0 verified equivalences): **UNRESOLVED** in this call — reported baseline figures from the packet, explicitly not re-run; no measurement was made here, so none is claimed as MEASURED or CHECKED.
- Non-claims: no claim that equality saturation/e-graphs are adopted or suitable as a merging engine; no claim that a detected pattern satisfies any contract; no claim of corpus-scale compression, generating system `B=(G,Theta,C,R)`, or evidence transfer from C0 subtree sharing to C4; no execution of any experiment, test, or Rust checker in this call.