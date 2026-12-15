## D.1 Executive conclusion

Hold the separate-object placement attributed to `meta_muse-ember-1.1_free.md`, with one revision: equality saturation may be investigated as a candidate generator, but not as a merging engine.

Reject the claim in `responses/R3/nvidia_nemotron-3-ultra-550b-a55b_free.md` that equivalence must be an explicit field on every `DeclRecord` and in the Ball archive, and reject its classification as SUPPORTED. Also reject, as a sole locus, the claim in `responses/R3/nvidia_nemotron-3.5-super-vl_free.md` that a contract-id gate in `detect.py`/`bucket_pairs` and `generalize.py` suffices. That gate is useful upstream, but candidate generation is not equivalence verification.

The existing Aleph approach should be **modified in one particular respect**: keep `DeclRecord`, `pack_records`/`unpack_records`, and Ball round-trip as structural storage, and represent equivalence as a separate, optional Equivalence IR object relating records, carrying its relation, checker, protected skeleton, erased structure, and obstruction class. Adopting only a per-record field would erase the distinction between an attribute of a record and a relation between records with a stated check. Adopting only a generation gate would erase the distinction between proposing a pair and discharging `P_i = G[sigma_i]`, `T_i = F[theta_i]`, or an obstruction witness `N(x)=N(y)` with `q(x)!=q(y)`.

This is not authorization for a new catalogue, a normal-form contract, or a corpus run.

## D.2 Established research

All references below are marked **unverified** because they were not opened in this call; they are starting points named for relevance, not evidence relied upon for a measured claim.

1. **Unification and anti-unification.** Plotkin, G. D., 1970, “A Note on Inductive Generalization.” No DOI/arXiv supplied here; **unverified**. Matters because `generalize.py:anti_unify` can propose a least general generalization, but a syntactic generalization is not by itself a typed substitution with reconstruction, nor a mathematical equivalence.

2. **Equality saturation / e-graphs.** Tate, R. et al., 2009, “Equality Saturation: A New Approach to Optimization”; Willsey, M. et al., 2021, “egg: Fast and Flexible Equality Saturation,” arXiv:2104.05004. **Unverified**. Matters because e-graphs represent many equalities efficiently, but merging e-classes is exactly the step that must be gated by a checker and a protected skeleton; otherwise `finSum_eq_period` could be merged with an unrelated carrier.

3. **Library learning / compression by abstraction.** Ellis, K. et al., 2021, “DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program synthesis,” arXiv:2006.08381. **Unverified**. Matters because it separates a learned library `G` from uses `sigma_i`; Aleph must likewise separate Ball structural sharing (C0) from a claimed generative system `B=(G,Theta,C,R)` and from shared laws (C4).

4. **Proof-producing rewriting / proof compression.** No specific opened reference is cited. **Unverified / unresolved**. Matters because `verify_archive` round-trip and digest agreement do not discharge kernel replay or mathematical equivalence, as `production.py:verification_report` already distinguishes.

No reference above is treated as adopted by the packet.

## D.3 Comparison against Aleph

**Keep.** `inventory.py:canon_module`, `module_components`, and `dependency_fingerprint` for identity and invalidation; `ir.py:DeclRecord`, `exact_key`, `type_key` for structural records with binder names erased from trees but kept in binder lists; `ball.py`/`production.py:pack_records`, `unpack_records`, `verify_archive` for storage round-trip; `production.py:budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` as engineering repairs, not theorems.

**Missing.** A first-class Equivalence IR object distinct from `DeclRecord`. It should reference record identities (module + name + fingerprints), state the relation type — proof-term compression, law instantiation, definitional equality, quotient descent, or obstruction — name the protected skeleton and erased structure, point to a checker obligation, and record status separately from Ball storage success. `search` setting `verified_pairs = 0` is honest; a sidecar object must not turn that into verified pairs by presence alone.

**Would duplicate.** Adding an equivalence field to every `DeclRecord` and to the Ball archive duplicates relation-level information into every record, forces a default/empty value for the overwhelming majority with no equivalence claim, and conflates `exact_key`/`type_key` structural identity with a checked relation. A contract-id gate inside `bucket_pairs` alone duplicates part of the checker at generation time while leaving no place to store the discharged relation, its skeleton, or its obstruction class. `detect.py` at line 631 still enumerates `itertools.combinations` in a bucket; `max_pairs_per_bucket` bounds emission, not enumeration, per the packet. A gate there does not solve that cost or prove equivalence.

**Contract status.** `nf.derivation.pdnf`, `nf.derivation.irnf`, and `nf.change.bqnf` in `omega_engine_normal_forms/index.yaml` are draft contracts; IRNF and BQNF have `verification_status: absent`. A contract id can be cited by an Equivalence IR object, but citing it cannot manufacture the absent evaluator. `WeightProfile.lean:SameProfile` by cross-multiplication is not an IRNF instance and does not state a gcd-1 primitive representative.

## D.4 Mathematics

Definitions, stated here, not executed on the corpus.

Let records be `r_i` with structural normal form `N(r_i)` (Ball/structural IR after binder-name erasure). Let `q` be a protected question / observation.

- Proof-term compression claim: `P_i = G[sigma_i]` for all `i`, with reconstruction checked.
- Law claim: `T_i = F[theta_i]`, a different claim from the first.
- Obstruction witness: `N(x)=N(y)` while `q(x)!=q(y)`.

An Equivalence IR object is a tuple `E = (A, B, R, S, Z, C, s)` where `A,B` are record references, `R` is the stated relation, `S` is the protected skeleton that `R` must preserve, `Z` is the structure `R` is allowed to erase, `C` is a checker obligation, and `s in {proposed, checked, refuted, obstructed}` is status. Crucially, `E` is not a field of `A` alone: swapping, refusing, or obstructing `R` does not change `N(A)`.

**Theorem (obstruction preservation, proved here in abstract form).** If `N(x)=N(y)` and `q(x)!=q(y)`, then no decoder `D` depending only on `N` can reconstruct both `q(x)` and `q(y)` correctly.

*Proof.* Suppose `D(N(z)) = q(z)` for all `z`. Then `q(x)=D(N(x))=D(N(y))=q(y)`, contradicting `q(x)!=q(y)`. ∎

This is the formal content of claim (3) in the packet. It shows why an obstruction must be representable as a successful *negative* result of an Equivalence IR object, not as a merged record and not as a missing field.

**Counterexample schema (not executed).** If a per-record field `equiv` is required to be total, then for a record `x` participating in no checked equivalence the field must be `null`/empty, which is indistinguishable in type from “not yet checked.” If it is required to be non-empty, unrelated records acquire spurious relations. Either way the field erases the distinction between *no claim*, *unchecked claim*, and *refuted/obstructed claim* — precisely the distinction `verification_report` preserves for digest-only versus full verification.

## D.5 Positive example

`fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`: `SameProfile` is stated by cross-multiplication, without division.

As a separate Equivalence IR object: `A,B` are the two weight-profile records; `R` is `SameProfile`; protected skeleton `S` is the ratio profile (equality of cross-products); erased structure `Z` is common positive scale and floating-point approximation, matching the IRNF skeleton list in the packet without claiming IRNF contract satisfaction; checker `C` is the cross-multiplication equality itself. No field need be added to every other `DeclRecord`, and the object can honestly record “not an IRNF instance; no gcd-1 representative stated.” This fits the separate-object placement and refutes the need for a universal field.

## D.6 Negative example

`finSum_eq_period` versus `FiniteCochain`, from `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` as summarized in the packet: `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`; it does not mention `FiniteCochain`, and identifying those carriers is refused.

Assumption that fails: “a detected structural pattern / shared normal form licenses identifying the carriers.” Under a per-record equivalence field or an ungated merge, `N(x)=N(y)` at the structural level would be recorded on the record as equivalence, erasing `q` = carrier identity (`CyclePeriod.C1` versus `FiniteCochain`). By the theorem in D.4, that pair is an obstruction witness for carrier identification, not a compression success.

The same pattern applies to the other packet counterexamples: `Descends` (`Factors` of `p` and `p ∘ t`, a total decoder) versus `quotientStep` (an endomorphism of `Image p`) — replacing one by `adequate_iff_quotient` is a different statement; and `no_partition_append_decoder` — an obstruction to a partition-append decoder, neither a reason to delete `combine_normalizeColumn` nor conversely licensed by it. A separate Equivalence IR object can store all three as `obstructed`/`refuted` with distinct `R` and `S`; a universal field or a generation gate alone cannot without conflating them with successes.

## D.7 Bounded experiment

Not run here. Proposed later experiment, no corpus run authorized by this response.

- **Inputs:** The pilot fixture referenced in the packet (12 definitional equalities recompiled, body matching misses 7, per the pilot note as quoted — not recomputed here), plus the named Lean declarations `WeightProfile.SameProfile`, `finSum_eq_period`, `Descends`/`quotientStep`, and `no_partition_append_decoder` as records/references.
- **Algorithm:** (1) Generate candidates with existing `detect.py:bucket_pairs` and `generalize.py:anti_unify`, optionally with a contract-id filter from `omega_engine_normal_forms/index.yaml` as a *proposal* gate only. (2) For each candidate, emit a separate Equivalence IR sidecar object `E` as in D.4; do not write to `DeclRecord` or the Ball archive. (3) Discharge `C` by the cheapest applicable checker: definitional recompilation for definitional claims, cross-multiplication for `SameProfile`, carrier check for `finSum_eq_period` vs `FiniteCochain`. (4) Equality saturation, if tried, runs only to propose candidates; merges require `C` to pass.
- **Expected outputs:** Sidecar list with statuses; `finSum_eq_period`/`FiniteCochain` marked obstructed on carrier; total-vs-quotient decoder marked distinct relations; `no_partition_append_decoder` marked obstructed; `SameProfile` marked checked under its own relation, not IRNF.
- **How to check:** Re-run `unpack_records` to confirm Ball archives unchanged; confirm `verification_report` still distinguishes digest-only from full verification; manually audit that no `E` with status `checked` lacks a checker result.
- **Success:** All 12 pilot equalities classified with checker evidence or explicit obstruction; zero carrier identifications of the `finSum_eq_period` type; no change to record round-trip.
- **Failure:** Any checked equivalence without a checker, any forced total field, or enumeration blow-up in `bucket_pairs` beyond the stated bound.
- **Resource bound:** Pilot-scale only (tens of records); wall-clock budget via existing `budget_exhausted` default semantics; no Math ingestion (190,773 files out of scope); abort if bucket enumeration exceeds a pre-set combination cap counted *before* emission.

## D.8 Recommendations

- **continue existing implementation** — Keep `DeclRecord`, Ball `pack_records`/`unpack_records`, and `verification_report` distinctions unchanged; do not add a universal equivalence field to records or archives.
- **prototype an alternative** — Prototype a separate Equivalence IR sidecar object carrying relation, checker, protected skeleton, erased structure, and obstruction class, per D.4/D.7.
- **repair existing implementation** — If a contract-id filter is added to `detect.py`/`generalize.py`, label it candidate-generation only; it must not set `verified_pairs` or discharge equivalence. Separately note the `bucket_pairs` enumeration bound as unresolved cost, not solved by the emission cap.
- **investigate a mathematical obstruction** — Formalize, for each named counterexample (`finSum_eq_period` vs `FiniteCochain`, total vs quotient decoder, `no_partition_append_decoder`), the protected question `q` that makes it an obstruction witness under D.4.
- **defer pending evidence** — Defer any equality-saturation merging engine and any corpus-scale claim pending a checker-gated pilot; defer IRNF/BQNF contract use while `verification_status: absent`.
- **reject** — Reject the universal per-record field placement and its SUPPORTED classification; reject a generation gate as the sole equivalence locus.

## D.9 Claim classification

- Separate Equivalence IR object is the correct locus; universal field rejected: **SUPPORTED** (by the packet's counterexamples and D.4 argument; not measured here).
- Obstruction theorem in D.4 (no decoder on `N` alone reconstructs both `q` values when `N(x)=N(y)`, `q(x)!=q(y)`): **PROVED** — proof given in D.4, abstract form only.
- `SameProfile` fits a separate object without IRNF satisfaction: **SUPPORTED** (packet states cross-multiplication form and non-instance status; not re-executed here).
- `finSum_eq_period`/`FiniteCochain`, total-vs-quotient decoder, and `no_partition_append_decoder` are distinct relations/obstructions, not merges: **SUPPORTED** (packet's summary of `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md`; not re-proved here).
- Contract-id gate in generation is insufficient for verification: **SUPPORTED** (draft contracts, absent verification for IRNF/BQNF, `verified_pairs=0` in `search`).
- Equality saturation as merging engine is unsafe without a checker: **CONJECTURED** as a systems claim; the gated-proposal variant is **UNRESOLVED** pending the D.7 pilot.
- Any corpus-scale compression, C4 law-sharing, or generating system for the 45,527 declarations: **UNRESOLVED** — not claimed.
- Bibliographic details in D.2: **UNRESOLVED / unverified** — none opened in this call.

Non-claims: no new catalogue proposed; no vote among the three recorded responses treated as authorization; no execution, measurement, or Lean proof performed in this call; no claim that Ball round-trip (49.85% four-module figure in the packet, not re-run) implies mathematical equivalence.