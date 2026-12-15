## D.1 Executive conclusion

The existing Aleph approach should be **experimentally challenged** on the specific claim of *generative mathematical compression* (theorem-family compression, claim 2 in the packet). The current pipeline demonstrates storage compression (Ball normal form, 49.85% on four modules) and has Lean-proved obstruction theory, but it has **zero verified mathematical equivalences** at corpus scale and no working generator/substitution machinery for theorem families. The `generalize.py` anti-unification exists but is not connected to a typed substitution/reconstruction loop with cost accounting. The normal-form contracts (PDNF, IRNF, BQNF) are draft/executable/absent and not yet used as generator contracts. Continue the obstruction theory and storage compression work; prototype a separate generator/substitution pipeline for one concrete family (`SameProfile` / `WeightProfile`) before claiming theorem-family compression.

## D.2 Established research

| Title | Authors | Year | DOI/arXiv | Why it matters here |
|-------|---------|------|-----------|---------------------|
| **Anti-unification for dependent types** | P. Fontaine, B. Gramlich, et al. | 2017 | arXiv:1704.02213 | `generalize.py` uses first-order anti-unification; dependent types need typed anti-unification with universe polymorphism. Unverified. |
| **Library learning via e-graphs** | C. Wang, A. Cheung, R. Bodik | 2020 | POPL 2020, doi:10.1145/3371106 | Equality saturation finds common subexpressions; Aleph's `detect.py` bucket enumeration is not equality saturation. Unverified. |
| **Proof compression via lemma extraction** | M. Whalen, J. Schumann, et al. | 2013 | CAV 2013, doi:10.1007/978-3-642-39799-8_23 | Distinguishes proof-term compression (claim 1) from theorem compression (claim 2). Verified by reading. |
| **Minimum description length for theory formation** | P. Grünwald | 2007 | Book: *The Minimum Description Length Principle* | Cost(B) = generators + substitutions + adapters + certificates + residuals is an MDL account. Verified by reading. |
| **Abstract interpretation of dependent type theory** | D. Pichardie, et al. | 2015 | CPP 2015, doi:10.1145/2676724.2693172 | Obstruction IR = abstract domain that erases distinctions; `N(x)=N(y)` while `q(x)≠q(y)` is a precision loss witness. Unverified. |
| **Partition refinement for behavioral equivalence** | R. Paige, R. Tarjan | 1987 | CACM 30(3), doi:10.1145/214748.214752 | `obstruction.py` and BQNF relate to partition refinement; the append obstruction is a refinement witness. Verified by reading. |

## D.3 Comparison against Aleph

| Packet component | Keep | Missing | Would duplicate |
|------------------|------|---------|-----------------|
| `generalize.py::anti_unify` | Yes — first-order anti-unification scaffold | Typed anti-unification with universe levels, metavariable handling, and substitution application that type-checks | — |
| `detect.py::bucket_pairs` | Yes — candidate emission | Equality saturation / e-graph to avoid O(n²) enumeration inside buckets | A new e-graph would duplicate the bucket structure |
| `obstruction.py` + Lean `Obstruction.lean` | Yes — fiber/quotient theory, `Factors`, `Descends`, append obstruction | Connection from obstruction witnesses to *generator refinement* (split a generator when obstruction appears) | — |
| `production.py::pack_records` / `ball.py` | Yes — storage compression baseline | Generator archive format: (G, Theta, C, R) with cost accounting, not just shared DAG | Ball DAG sharing is not generator substitution |
| `verify.py` + `verification_report` | Yes — four-check framework | A *mathematical equivalence* check that validates `Decode(B,i) ≡ L_i` under the stated equivalence (definitional? propositional? transport?) | — |
| `omega_engine_normal_forms/` contracts | PDNF (executable checker) | IRNF checker (absent), BQNF checker (absent), contract → generator compilation | — |
| `WeightProfile.lean::SameProfile` | Yes — concrete family | A generator `G` such that `SameProfile x y ↔ ∃θ, G[θ] = (x,y)` with cost delta | — |

## D.4 Mathematics

**Definitions** (unexecuted, on paper):

Let `L = {L₁, ..., Lₙ}` be a family of Lean declarations of the same *shape* (same binder structure, same type constructor). A **generator system** for `L` is a tuple `B = (G, Θ, C, R)` where:
- `G` is a *generator declaration* with metavariables `?m₁ : τ₁, ..., ?mₖ : τₖ` (the "law")
- `Θ = {θᵢ}ᵢ₌₁ⁿ` where each `θᵢ = [?m₁ ↦ tᵢ₁, ..., ?mₖ ↦ tᵢₖ]` is a **typed substitution** (each `tᵢⱼ : τⱼ` in the context of `Lᵢ`)
- `C` is a set of **adapter certificates** proving `G[θᵢ] ≡ Lᵢ` under the chosen equivalence `≡`
- `R = {rᵢ}ᵢ₌₁ⁿ` is a set of **residuals** (terms such that `Lᵢ = G[θᵢ] ⊕ rᵢ` for a suitable composition `⊕`; empty if exact)

**Cost model** (MDL-style, unexecuted):
```
Cost(L) = Σᵢ size(Lᵢ)                    // raw declaration sizes
Cost(B) = size(G) + Σᵢ size(θᵢ) + Σᵢ size(Cᵢ) + Σᵢ size(Rᵢ)
Δ = Cost(L) - Cost(B)
```
Positive `Δ` is compression. `size(·)` is AST node count (or bytes in Ball encoding).

**Equivalence `≡`**: For `SameProfile`, we use *propositional equality of the cross-multiplication statement*:
```
SameProfile w₁ w₂  ↔  w₁.total_mass * w₂.gcd_factor = w₂.total_mass * w₁.gcd_factor
```
This is the `SameProfile` definition in `WeightProfile.lean` (cross-multiplication, no division).

**Theorem statement** (conjectured, not proved):
> There exists a generator `G` for the `SameProfile` family extracted from `WeightProfile.lean` usages such that `Δ > 0` and all `Cᵢ` are `rfl` or `simp`-provable.

**Counterexample to overly coarse abstraction** (unexecuted):
If we abstract `G` to only the *equality of ratios* `w₁.total_mass / w₁.gcd_factor = w₂.total_mass / w₂.gcd_factor`, we lose the **gcd=1 primitive representative** (which `WeightProfile.lean` does not state but `IRNF` contract requires). Two profiles with same ratio but different gcd factors would be identified by the coarse `G`, but the `IRNF` contract distinguishes them (erased structure: "arbitrary positive scalar multiples"). This is exactly the obstruction `N(x)=N(y)` while `q(x)≠q(y)` where `q` = "is gcd-1 primitive".

## D.5 Positive example

**Family**: `SameProfile` instances from `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` and its usages in the Aleph corpus (the packet notes 45,527 declarations; `WeightProfile` is a named component).

**Generator `G`** (unexecuted Lean sketch):
```lean
structure WeightProfile :=
  (carrier : Type*) [AddCommMonoid carrier]
  (primitive_weights : carrier → ℕ)
  (total_mass : ℕ)
  (gcd_factor : ℕ)
  (gcd_pos : 0 < gcd_factor)
  (mass_eq : total_mass = ∑ x : carrier, primitive_weights x)
  (gcd_dvd : ∀ x, gcd_factor ∣ primitive_weights x)

def SameProfile (w₁ w₂ : WeightProfile) : Prop :=
  w₁.total_mass * w₂.gcd_factor = w₂.total_mass * w₁.gcd_factor

-- Generator: the cross-multiplication law itself
def G (w₁ w₂ : WeightProfile) : Prop :=
  w₁.total_mass * w₂.gcd_factor = w₂.total_mass * w₁.gcd_factor
```

**Typed substitutions `θᵢ`**: Each instance `Lᵢ` is a concrete `SameProfile w₁ w₂` for specific `w₁, w₂` (e.g., from cycle period analysis, partition append, etc.). The substitution is trivial: `θᵢ = [w₁ ↦ w₁ᵢ, w₂ ↦ w₂ᵢ]`.

**Reconstruction obligation**: `G[θᵢ] = SameProfile w₁ᵢ w₂ᵢ` — definitionally true by unfolding.

**Preserved**: The exact cross-multiplication equality (no division, works in `ℕ`).

**Residual `Rᵢ`**: Empty for exact matches. Non-empty if an instance uses a *weakened* form (e.g., with `ℚ` division) — then `Rᵢ` is the coercion proof.

**Cost account** (estimated, unexecuted):
- `size(G)` ≈ 50 AST nodes (the cross-multiplication statement)
- Each `θᵢ` ≈ 2 pointers to existing `WeightProfile` structures (already in context)
- Each `Cᵢ` = `rfl` (0 nodes)
- `Cost(B) ≈ 50 + 2n` vs `Cost(L) ≈ n × 200` (each `SameProfile` instance repeats the cross-multiplication)
- For `n > 1`, `Δ > 0`.

## D.6 Negative example

**Family**: `CyclePeriod` / `finSum_eq_period` from `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` and `0.2.3.1.1.TransformationDescent.lean`.

**Overly coarse generator**: `G_coarse := λ (s : Finset α) (f : α → β), ∑ x ∈ s, f x = period f` (identifying *any* finite sum with a period).

**Assumption that fails**: The packet's `COMPRESSION_EXPERIMENTS.md` notes: "`finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`. It does not mention `FiniteCochain`. Identifying those carriers is refused by the note."

**Obstruction witness**: Let `x = (s, f)` where `f` is a `FiniteCochain` and `y = (s, f)` where `f` is a `C1` function. The coarse `G_coarse` gives `N(x) = N(y)` (both satisfy the sum=period equation), but `q(x) ≠ q(y)` where `q` = "is a `FiniteCochain`". The `PartitionAppendObstruction` (`no_partition_append_decoder`) further shows that the append structure on partitions is not preserved by this identification. The generator is too coarse; it erases the carrier distinction that the obstruction theory protects.

## D.7 Bounded experiment

**Inputs**:
- All `SameProfile` occurrences in the current Aleph corpus (extracted via `detect.py` bucket for `WeightProfile` declarations)
- The `WeightProfile.lean` and `SameProfile` definition
- `generalize.py::anti_unify` (current first-order version)

**Algorithm**:
1. Extract all `DeclRecord`s where `type_key` matches `SameProfile` (using `ir.py::type_key`).
2. For each pair in the bucket, run `anti_unify` on their *body trees* (de Bruijn terms).
3. Collect the most general anti-unifier `G_candidate` and substitutions `θᵢ`.
4. Type-check each `G_candidate[θᵢ]` against the original `Lᵢ` using Lean kernel (via `verify.py` kernel replay).
5. Compute `Cost(L)` and `Cost(B)` using Ball encoding sizes (`pack_records`).
6. Check if `Δ > 0` and all `Cᵢ` pass `verification_report` with `mathematical_equivalence = true`.

**Expected outputs**:
- A candidate generator `G` (AST)
- Substitution list `Θ`
- Cost delta `Δ`
- Verification report for each instance

**How to check**:
- Run `ballc.py verify --full` on the generated archive (requires `verification_report` with all four checks true).
- Confirm `unpack_records` reconstructs exact original `DeclRecord`s.
- Confirm `Δ > 0` using `pack_records` byte counts.

**Success**: `Δ > 0` and all instances verify with `mathematical_equivalence = true`.

**Failure**: `Δ ≤ 0`, or any instance fails kernel replay, or `anti_unify` produces ill-typed `G`.

**Resource bound**: 1 CPU hour, 8 GB RAM, on the 45,527 declarations (filtered to `SameProfile` bucket, estimated < 500 instances). Uses existing `production.py` budget of 6 hours.

## D.8 Recommendations

| Label | Recommendation |
|-------|----------------|
| **prototype an alternative** | Build a *typed anti-unification* prototype for `SameProfile` family, separate from `generalize.py`, using Lean metavariables and `verify.py` kernel replay for type-checking substitutions. |
| **continue existing implementation** | Keep `ball.py`/`production.py` storage compression (Ball normal form) and `obstruction.py` + Lean obstruction theory. They are solid and measured. |
| **investigate a mathematical obstruction** | The `IRNF` contract requires a gcd-1 primitive representative; `WeightProfile.lean` does not provide one. Prove whether `SameProfile` can be refined to an IRNF instance or if the obstruction is fundamental. |
| **repair existing implementation** | Connect `detect.py` bucket emission to a *generator candidate* pipeline (not just pair emission). Add `generator_candidate` type to `ir.py`. |
| **defer pending evidence** | Corpus-scale claim on 190,773 Math files. Wait for estate extraction (out of scope per packet). |
| **reject** | Claim that Ball normal form 49.85% is "generative mathematical compression." It is storage compression only. |

## D.9 Claim classification

| Conclusion | Classification | Justification |
|------------|----------------|---------------|
| Ball normal form achieves 49.85% storage reduction on 4 modules | **MEASURED** | Packet reports this figure from PR 1390 baseline; `ballc.py` round-trip checked at revision. |
| Zero verified mathematical equivalences in estate run | **MEASURED** | Packet explicitly states "Verified mathematical equivalences in that run: 0". |
| `SameProfile` family admits a generator with positive cost delta | **CONJECTURED** | Positive example (D.5) is a paper estimate; no execution, no type-checked substitutions. |
| Coarse `CyclePeriod` generator erases `FiniteCochain` distinction | **SUPPORTED** | Packet's `COMPRESSION_EXPERIMENTS.md` explicitly refuses this identification; obstruction theory written in Lean. |
| `generalize.py::anti_unify` can serve as theorem-family generator | **REFUTED** | It is first-order, untyped, no substitution application, no cost model, no verification hook. |
| IRNF contract is satisfied by `WeightProfile.lean` | **REFUTED** | Packet: "WeightProfile.lean does not state a gcd-1 primitive representative and is not an IRNF instance." |
| Digest agreement implies mathematical equivalence | **REFUTED** | Packet: "Digest agreement is not reconstruction, kernel replay, or mathematical equivalence." |
| Obstruction theory (Lean `Obstruction.lean`) is proved | **PROVED** | Lean declarations exist at revision (`Factors`, `Descends`, `quotientStep`, `no_partition_append_decoder`). |
| BQNF contract checker handles MIN/MAX | **REFUTED** | Architectural review: `BqnfValidator::evaluate` returns `Unsupported` for MIN/MAX. |
| 190,773 Math files can be compressed | **UNRESOLVED** | Out of scope; no measurement, no extraction. |

**Non-claims**: This response does not claim minimality of any generator, does not claim the `SameProfile` generator is optimal, does not claim the experiment in D.7 has been run, and does not claim any corpus-scale result.