## D.1 Executive conclusion

Central conclusion: Aleph IR currently has storage compression (`pack_records` / `unpack_records`, `NORMAL_FORM` = `AlephIR.BallNormalForm`, `ballc.py` round-trip) but zero verified mathematical equivalences and no established generative compression candidate `B = (G, Θ, C, R)` with a stated equivalence and a positive cost delta. The reported 49.85% four-module Ball reduction is storage compression of exported records, not a generator theorem.

The existing approach should be **continued** for storage/packing hygiene (`pack_records`, `unpack_records`, `verify_archive`, `DeclRecord`, `canon_module`, `dependency_fingerprint`) and **experimentally challenged** for generative compression: do not treat `bucket_pairs` output, `anti_unify` candidates, or C0 subtree sharing as mathematical compression until a generator is proposed for a named family, a reconstruction obligation is stated, and a full cost account (generators, substitutions, adapters, certificates, residuals) shows positive cost delta. In one particular respect: freeze claims of mathematical compression pending the bounded experiment in D.7.

## D.2 Established research

All references below are **unverified**: I did not open them in this call, and the packet itself says a reference a model remembers but did not open must be marked unverified.

1. **Equality saturation / e-graphs.** Tate et al., "Equality saturation: a new approach to optimization", PLDI 2009. DOI/arXiv: unverified. Why it matters: motivates structural sharing over expression DAGs and congruence closure, relevant to `DeclRecord` trees and the `pack_records` shared DAG, but e-graph equivalence is structural, not mathematical equivalence of theorems.

2. **egg.** Willsey et al., "egg: Fast and Extensible Equality Saturation", PLDI 2021; arXiv id unverified. Why it matters: named in the packet as a starting point; not adopted by Aleph. Could support the Structural IR view but does not by itself discharge a generative reconstruction obligation.

3. **Typed anti-unification.** Plotkin (1970) and Reynolds (1970); modern formulations by Kutsia et al. DOI/arXiv: unverified. Why it matters: underlies `anti_unify` in `generalize.py` and candidate pair generation in `detect.py`; anti-unification yields a candidate generator shape but not a reconstruction obligation, certificate, or cost model.

4. **Minimum Description Length.** Rissanen, "Modeling by shortest data description", *Automatica* 14(5), 1978. DOI/arXiv: unverified. Why it matters: provides the cost-delta intuition (`Cost(L) - Cost(B)`), but must be instantiated with generators, substitutions, adapters, certificates, and residuals as the assignment requires.

5. **Library learning / DreamCoder.** Ellis et al., "DreamCoder: growing generalizable, interpretable knowledge with wake-sleep Bayesian program learning", arXiv id unverified (circa 2021). Why it matters: closest existing shape to `B = (G, Θ, C, R)` — a library of generators plus substitutions; not adopted by Aleph.

6. **LeanDojo.** Yang et al., "LeanDojo: Theorem Proving with Retrieval from Lean's Mathematical Library", arXiv id unverified. Why it matters: relevant to Lean corpus extraction (45,527 declarations; 190,773 Math files awaiting), but estate extraction and Math ingestion are out of scope for this campaign and LeanDojo is not adopted.

## D.3 Comparison against Aleph

**Keep (continue existing implementation):**
- `pack_records`, `unpack_records`, `verify_archive` in `fm/aleph_ir/aleph_ir/production.py` for storage round-trip; `ballc.py` entry calling `aleph_ir.ball.main`.
- `NORMAL_FORM` = `AlephIR.BallNormalForm` and the shared-DAG / string-table / literal encoding design in `production.py` and `ball.py`.
- `DeclRecord`, `exact_key`, `type_key` in `ir.py`: de Bruijn trees with binder names erased and kept in binder lists, suitable for a Structural IR.
- `canon_module`, `module_components`, `dependency_fingerprint` in `inventory.py` for module identity and invalidation (`A.«B.C»` vs `A.B.C`).
- `bucket_pairs` in `detect.py` for bounded candidate-pair emission (`max_pairs_per_bucket` caps emission, not the `itertools.combinations` loop).
- `anti_unify` in `generalize.py` for typed anti-unification candidate generation.
- `resume_reuse_decision`, `verification_report`, `budget_exhausted`, `package_ownership`, `classify_shards` in `production.py` for production hygiene.

**Missing:**
- No `Decode(B, i)` function; no representation of `G`, `Θ`, `C`, or `R`.
- No declared equivalence relation (`≃`) tying a reconstructed `DeclRecord` to its source (definitional, propositional, kernel replay, or mathematical equivalence).
- No cost model: `Cost(L)` and `Cost(B)` including generators, substitutions, adapters, certificates, and residuals; no positive cost-delta check.
- No normal-form contract enforcement: `omega_engine_normal_forms/` contracts are draft; `nf.derivation.irnf` has `verification_status: absent` and no bound local contract evaluator; `nf.change.bqnf` is `theory_status: proposed`; Rust `BqnfValidator::evaluate` returns `Unsupported` for MAX and MIN (per the architectural review, not re-executed).
- No link from `detect.py` buckets to named Lean declarations (`Descends`, `SameProfile`, `Factors`, `finSum_eq_period`) with a reconstruction obligation.
- `search` in the production payload sets `verified_pairs` to 0; digest agreement is not reconstruction, kernel replay, or mathematical equivalence.

**Would duplicate an existing function:**
- A new pair-enumeration loop would duplicate `bucket_pairs`; any bounded generator search should call `bucket_pairs` rather than reimplement `itertools.combinations`.
- A new archive format would duplicate `pack_records` / `unpack_records`; storage compression is already present.
- Recomputing module invalidation fingerprints would duplicate `dependency_fingerprint` in `inventory.py`.

## D.4 Mathematics

All formulas below are **unexecuted**; no Lean or Python was run in this call.

**Definitions.** Let `L_i` be a `DeclRecord` from `ir.py` with type tree `τ_i`, body tree `β_i`, binder lists, and dependency lists (de Bruijn; binder names erased). A candidate generator system is `B = (G, Θ, C, R)` where `G` is a finite set of generator declarations, `Θ = {θ_i}` is a set of typed substitutions, `C` holds adapters/certificates, and `R` holds residuals. `Decode(B, i)` applies `θ_i` to some `g ∈ G`, adds residual `r_i ∈ R`, and returns a `DeclRecord`.

**Equivalence `≃` (stated, not checked).** I take the base obligation to be definitional equality of reconstructed and source `DeclRecord`s: same de Bruijn type and body trees, binder lists equal up to renaming, same module/name/kind. Propositional equality witnessed by a certificate in `C` checked by the Lean kernel is a stronger, separate obligation; `verification_report` distinguishes `record_reconstruction`, `kernel_replay`, and `mathematical_equivalence`, and `digest_only` is explicitly not the other three.

**Cost.** `Cost(L) = Σ_i |L_i|` (tree nodes plus binder lists). `Cost(B) = |G| + Σ_i |θ_i| + |C| + |R|`. Cost delta `Δ = Cost(L) - Cost(B)`. A valid generative compression requires `Δ > 0`; fewer visible declarations is not, by itself, compression.

**Theorem (unexecuted, conditional).** If `∀i ∈ [n]. Decode(B, i) ≃ L_i` and `Δ > 0`, then `B` is a generative compression of `L`. No proof is given here because no candidate has been validated on any declaration.

**Counterexample (unexecuted, from packet notes).** `finSum_eq_period` in `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` only and does not mention `FiniteCochain`. A generator that identifies these carriers because both are "period-like" assumes `period` covers `FiniteCochain`; that assumption fails. Likewise `SameProfile` in `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` is proved by cross-multiplication without division and lacks a gcd-1 primitive representative, so it is not an `nf.derivation.irnf` instance; a name match is not contract satisfaction.

## D.5 Positive example

Use the `SameProfile` family from `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` (cross-multiplication, without division).

**Family.** Declarations `d_i : SameProfile (a_i, b_i) (c_i, d_i)` proved by `a_i * d_i = c_i * b_i` over natural numbers.

**Generator `G` (unexecuted pseudo-Lean):**
```
theorem same_profile_law {α β γ δ : ℕ} (h : α * δ = γ * β)
  : SameProfile (α, β) (γ, δ) := ...
```

**Typed substitutions.** `θ_i = {α ↦ a_i, β ↦ b_i, γ ↦ c_i, δ ↦ d_i}` for each declaration `d_i`.

**Reconstruction obligation.** `Decode(B, i)` must produce a `DeclRecord` whose type tree is `SameProfile (a_i, b_i) (c_i, d_i)` and whose body tree is definitionally equal to the cross-multiplication proof term in `WeightProfile.lean`; binder lists match and de Bruijn indices align.

**Preserved.** The exact `SameProfile` relation, the cross-multiplication certificate, and natural-number arithmetic (no division, no floating point).

**Residual `R`.** Any profile declaration using division, rational coercion, or floating-point weights cannot be generated by `same_profile_law`; it is stored explicitly as a residual.

**Cost account (unexecuted).** `Cost(L) = Σ size(proof term_i)`. `Cost(B) = size(same_profile_law) + Σ |θ_i| + |R| + |C|`. If the family is large and each substitution is four naturals, `Δ > 0` is plausible but not claimed minimal and not executed.

**Counterexample to an overly coarse abstraction (unexecuted).** Extending `same_profile_law` to floating-point weights because `nf.derivation.irnf` lists "floating-point approximations" as erased structure would break exactness: `1.0 * 2.0 = 2.0` and `1.0 * 2.0000001 = 2.0000001` are not the same profile under exact cross-multiplication. The generator must remain typed over naturals/integers.

## D.6 Negative example

**Counterexample.** `finSum_eq_period` in `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` only; it does not mention `FiniteCochain`.

**Assumption that fails.** "One period generator covers all period-like declarations." This fails because the carrier/type index is part of the declaration identity. Erasing it gives `N(x) = N(y)` while `q(x) ≠ q(y)` where `q` is the carrier; the pair is an obstruction witness, not successful compression.

**Related.** `Descends` is `Factors` of `p` and `p ∘ t`; `quotientStep` is an endomorphism of `Image p`. A total decoder is not a quotient decoder, so assuming that reconstruction implies quotient validity also fails.

## D.7 Bounded experiment

**Inputs.** JSONL shards for a bounded fixture, e.g. all declarations in `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` plus a bounded subset of `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`, `N ≤ 50`, with `artifact_digest` matching. Do not read the 190,773 Math files; estate extraction is out of scope.

**Algorithm.**
1. `classify_shards` selects modules; refuse missing JSONL or bytes not matching `artifact_digest`.
2. Build `DeclRecord`s via `ir.py`; bucket with `bucket_pairs` from `detect.py`, `max_pairs_per_bucket = 10`.
3. For each candidate pair, call `anti_unify` from `generalize.py` to obtain a candidate generator and typed substitution.
4. Attempt `Decode`: apply the substitution to the generator and compare the reconstructed `DeclRecord` type/body trees to the source using `exact_key` / `type_key`; record matches and mismatches.
5. Compute `Cost(L)` and `Cost(B)` (tree nodes + substitution entries + residuals + certificates); check `Δ > 0` and `verified_pairs > 0`.
6. Run `verify_archive` / `verification_report`; require `record_reconstruction` true and `full_verification` true (digest-only is insufficient). Enforce `budget_exhausted` within the wall-clock bound.

**Expected outputs.** Candidate `G`, `Θ`, `R`, `C`; cost delta `Δ`; boolean `all_reconstruct`; `verified_pairs` count.

**How to check.** `unpack_records` round-trips the input records; `verification_report` shows all four checks true; `budget_exhausted` is false.

**Success.** `all_reconstruct = true`, `Δ > 0`, and `verified_pairs = N` for the chosen family.

**Failure.** Any `Decode` mismatch, `Δ ≤ 0`, or `verified_pairs = 0` (the current `search` baseline).

**Resource bound.** Wall-clock ≤ 30 minutes (well under `DEFAULT_RUNTIME_BUDGET_S` of 6 hours), memory ≤ 4 GB, pair enumeration capped by `max_pairs_per_bucket`. This experiment is **not executed** in this call.

## D.8 Recommendations

- Continue existing implementation: `pack_records` / `unpack_records` / `verify_archive`, `ballc.py`, `DeclRecord`, `canon_module`, `dependency_fingerprint` for storage and module hygiene.
- Repair existing implementation: wire `search` so `verified_pairs` is not hard-coded to 0, and ensure `verification_report` requires all four checks for `full_verification` without confusing `digest_only` with reconstruction.
- Prototype an alternative: implement `Decode(B, i)` and cost accounting for the `SameProfile` family as unexecuted Python/Lean, calling `anti_unify` and `bucket_pairs` rather than rewriting them.
- Investigate a mathematical obstruction: the gap between `Descends`/`Factors` (total decoder) and `quotientStep` (quotient endomorphism of `Image p`), and the `finSum_eq_period` vs `FiniteCochain` carrier mismatch.
- Defer pending evidence: corpus-scale claims about 45,527 declarations or 190,773 Math files; `nf.derivation.irnf` evaluation (no bound local contract evaluator); `nf.change.bqnf` for MIN/MAX.
- Reject: treating the `bucket_pairs` emission cap as proof that enumeration stopped; treating 49.85% storage reduction as a generator theorem; treating `anti_unify` candidates as verified mathematical equivalences; treating a name match with `irnf` as contract satisfaction; claiming minimality.

## D.9 Claim classification

- "Aleph has storage compression via `pack_records`/`unpack_records`." — SUPPORTED by packet documentation (49.85% reported, not re-run here); not MEASURED by me.
- "Verified mathematical equivalences in the estate run were 0." — SUPPORTED by packet documentation; not re-run by me.
- "No generative compression candidate `B` with positive cost delta is established for the 45,527 declarations." — UNRESOLVED (the packet labels this conjectural; I provide no proof or execution).
- "`SameProfile` is not an `nf.derivation.irnf` instance." — SUPPORTED by the packet's compression note; not independently verified by me.
- "`finSum_eq_period` does not mention `FiniteCochain`." — SUPPORTED by packet documentation; not re-checked by me.
- "The bounded experiment in D.7 would succeed or fail as stated." — UNRESOLVED; not executed.
- All citations in D.2 — UNVERIFIED (not opened).

**Non-claims:** I do not claim minimality. I do not claim the 49.85% figure is confirmed by me. I do not claim any Lean or Python code was executed. I do not claim any DOI or arXiv identifier was opened. Agreement with this prompt is not evidence.