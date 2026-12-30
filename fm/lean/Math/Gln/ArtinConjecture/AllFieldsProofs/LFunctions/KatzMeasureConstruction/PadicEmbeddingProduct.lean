import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearForm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
import Mathlib.NumberTheory.Padics.Hensel
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.LinearFormBound
open ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

theorem witt_of_padic (q : ℚ_[p]) (h : ‖q‖ ≤ 1) : algebraMap ℚ_[p] ℂ_[p] q ∈ ArtinSoluble.Z.K.Witt p := by
  suffices ∀ z : ℤ_[p], algebraMap ℚ_[p] ℂ_[p] z ∈ ArtinSoluble.Z.K.Witt p from this ⟨q, h⟩
  intro z
  refine PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) ∈ ArtinSoluble.Z.K.Witt p) z
    ((Subring.isClosed_topologicalClosure _).preimage ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)) fun n => ?_
  simp

theorem range_split {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} (hs : Std ι E ιE) (e : E) :
    ι (ιE e) ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
  obtain ⟨x, ha, hb⟩ := hs.split
  set c := ComplexEmbedding.conjugate ιE with hc
  have hb' : ‖ι (c x)‖ = 1 := le_antisymm (ArtinSoluble.Z.K.Ad.norm_int ι c x) hb
  have hab : ι (ιE x) ≠ ι (c x) := fun h => by rw [h, hb'] at ha; exact lt_irrefl _ ha
  have ne : ιE ≠ c := fun h => hab (by rw [← h])
  have univ : (Finset.univ : Finset (E →+* ℂ)) = {ιE, c} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_pair ne, Embeddings.card, hs.quad]
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (t : ℂ) = ιE x + c x := ⟨Algebra.trace ℤ (𝓞 E) x, by
    have h := trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := (x : E))
    rw [← Algebra.coe_trace_int, map_intCast, ← (RingHom.equivRatAlgHom (R := E) (S := ℂ)).sum_comp, univ, Finset.sum_pair ne] at h
    exact h⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℂ) = ιE x * c x := ⟨Algebra.norm ℤ x, by
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : E)
    rw [← Algebra.coe_norm_int, map_intCast, ← (RingHom.equivRatAlgHom (R := E) (S := ℂ)).prod_comp, univ, Finset.prod_pair ne] at h
    exact h⟩
  have tn : ‖(t : ℤ_[p])‖ = 1 := by
    have : ‖(t : ℂ_[p])‖ = 1 := by
      rw [← map_intCast ι t, ht, map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hb']; exact ha.ne), hb', max_eq_right ha.le]
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) t, norm_algebraMap'] at this
    rw [PadicInt.norm_def]; simpa using this
  have nn : ‖(n : ℤ_[p])‖ < 1 := by
    have : ‖(n : ℂ_[p])‖ < 1 := by
      rw [← map_intCast ι n, hn, map_mul, norm_mul, hb', mul_one]; exact ha
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) n, norm_algebraMap'] at this
    rw [PadicInt.norm_def]; simpa using this
  obtain ⟨z, hz, hz', -⟩ := hensels_lemma (R := ℤ)
    (F := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n) (a := (0 : ℤ_[p])) (by simpa [tn] using nn)
  have z1 : ‖(z : ℚ_[p])‖ < 1 := by
    have : ‖z‖ < 1 := by simpa [tn] using hz'
    rwa [PadicInt.norm_def] at this
  set Z := algebraMap ℚ_[p] ℂ_[p] z with hZ
  have eq : (Z - ι (ιE x)) * (Z - ι (c x)) = 0 := by
    have h0 : (z : ℚ_[p]) ^ 2 - (t : ℚ_[p]) * z + (n : ℚ_[p]) = 0 := by
      have hz2 : z ^ 2 - (t : ℤ_[p]) * z + (n : ℤ_[p]) = 0 := by simpa using hz
      exact_mod_cast congrArg (fun u : ℤ_[p] => (u : ℚ_[p])) hz2
    have h1 := congrArg (algebraMap ℚ_[p] ℂ_[p]) h0
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero, ← hZ] at h1
    rw [← map_intCast ι t, ← map_intCast ι n, ht, hn, map_add, map_mul] at h1
    linear_combination h1
  have Zx : Z = ι (ιE x) := by
    rcases mul_eq_zero.1 eq with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have : ‖Z‖ < 1 := by rw [hZ, norm_algebraMap']; exact z1
      rw [sub_eq_zero.1 h, hb'] at this
      exact lt_irrefl _ this
  have li : LinearIndependent ℚ ![(1 : E), (x : E)] := by
    rw [LinearIndependent.pair_iff]
    intro r s h
    by_cases s0 : s = 0
    · subst s0; simpa using h
    · exfalso
      apply hab
      rw [Rat.smul_def, Rat.smul_def, mul_one] at h
      have h1 := congrArg ιE h
      have h2 := congrArg c h
      simp only [map_add, map_mul, map_ratCast, map_zero] at h1 h2
      exact congrArg ι (mul_left_cancel₀ (Rat.cast_ne_zero.2 s0) (by linear_combination h1 - h2))
  have top := li.span_eq_top_of_card_eq_finrank (by simp [hs.quad])
  obtain ⟨r, s, he⟩ : ∃ r s : ℚ, r • (1 : E) + s • (x : E) = e := by
    have := top ▸ Submodule.mem_top (x := e)
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at this
    exact this
  refine ⟨r + s * z, ?_⟩
  rw [← he, Rat.smul_def, Rat.smul_def, mul_one]
  simp only [map_add, map_mul, map_ratCast, ← hZ, Zx]

variable {K : Type} [Field K] [NumberField K]

theorem padicEmb_hom (σ : K →+* ℂ) : ∃ (w : FinitePlaceType K) (e : w.adicCompletion K →+* ℂ_[p]), ArtinSoluble.Z.K.Induces ι σ w ∧
    (∀ x y, ‖e x‖ ≤ ‖e y‖ ↔ Valued.v x ≤ Valued.v y) ∧ (∀ k : K, ArtinSoluble.Z.K.padicEmb ι σ (algebraMap K (FiniteAdeles₆ K) k) = ι (σ k)) ∧
      ∀ x : FiniteAdeles₆ K, ArtinSoluble.Z.K.padicEmb ι σ x = e (x w) := by
  obtain ⟨w, h, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, -, he, hv, hx⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec h
  exact ⟨w, e, h, hv, fun k => (hx _).trans (he k), hx⟩

theorem prod_range {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} (hs : Std ι E ιE) [Algebra E K] (x : FiniteAdeles₆ K) :
    (∏ σ ∈ Φ E ιE K, ArtinSoluble.Z.K.padicEmb ι σ x) ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
  refine ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on (p := fun x : FiniteAdeles₆ K => (∏ σ ∈ Φ E ιE K, ArtinSoluble.Z.K.padicEmb ι σ x) ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) x
    ((algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range.preimage
      (continuous_finsetProd _ fun σ _ => ArtinSoluble.Z.K.Ad.continuous_padicEmb ι σ)) fun k => ?_
  have e : ∏ σ ∈ Φ E ιE K, ArtinSoluble.Z.K.padicEmb ι σ (algebraMap K (FiniteAdeles₆ K) k) = ι (∏ σ ∈ Φ E ιE K, σ k) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    obtain ⟨_, _, _, _, h, _⟩ := padicEmb_hom (ι := ι) σ
    exact h k
  rw [e]
  let _ : Algebra E ℂ := ιE.toAlgebra
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  have hn : ιE (Algebra.norm E k) = ∏ τ : K →ₐ[E] ℂ, τ k := Algebra.norm_eq_prod_embeddings E ℂ k
  rw [show (∏ σ ∈ Φ E ιE K, σ k) = ιE (Algebra.norm E k) from ?_]
  · exact range_split hs _
  rw [hn]
  refine (Finset.prod_bij' (fun (τ : K →ₐ[E] ℂ) _ => τ.toRingHom)
    (fun σ hσ => ⟨σ, fun r => DFunLike.congr_fun (Finset.mem_filter.1 hσ).2 r⟩)
    (fun τ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun r => τ.commutes r⟩)
    (fun σ _ => Finset.mem_univ _) (fun τ _ => rfl) (fun σ _ => rfl) (fun τ _ => rfl)).symm

end ArtinAllFieldsLemmas.LinearFormBound
