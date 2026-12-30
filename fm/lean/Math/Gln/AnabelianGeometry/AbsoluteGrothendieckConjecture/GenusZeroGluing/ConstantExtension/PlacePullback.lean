import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.ContinuousRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.Basic

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia Polynomial
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

theorem valuation_eq_one_of_inv_mem {L : Type} [Field L] {O : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at h1 h2
  rw [map_inv₀] at h2
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have h3 : 1 < (O.valuation x)⁻¹ := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (by simpa using h0), hlt⟩
  exact absurd h2 (not_le.2 h3)

theorem valuation_eq_one_of_isAlgebraic₂ {F L : Type} [Field F] [Field L] [Algebra F L] {O : ValuationSubring L}
    (hK : ∀ c : F, algebraMap F L c ∈ O) {z : L} (hz : IsAlgebraic F z) (h0 : z ≠ 0) : O.valuation z = 1 :=
  valuation_eq_one_of_inv_mem h0 (ge_int_mem hK hz.isIntegral) (ge_int_mem hK (IsAlgebraic.inv_iff.2 hz).isIntegral)

theorem valuation_mul_lt_one_of_mem₅ {L : Type} [Field L] {O : ValuationSubring L} {x y : L} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy)) hx

section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

theorem isAlgebraic_closureEmbedding (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) {z : Ω} (hz : IsAlgebraic k z) :
    IsAlgebraic K (closureEmbedding hι hι' u hv z) := by
  obtain ⟨x, rfl⟩ := exists_embedding_eq_of_isAlgebraic₂ hι hz
  rw [closureEmbedding_embedding]; exact isAlgebraic_embedding_ext hι' x

theorem inertia_closureRestrictHom (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) {O' : ValuationSubring Ω'}
    {γ : Ω' ≃ₐ[RatFunc K] Ω'} (hγ : Ine K O' γ) :
    Ine k (O'.comap (closureEmbedding hι hι' u hv)) (closureRestrictHom hι hι' u hv γ) := by
  refine ⟨fun z hz => (closureEmbedding hι hι' u hv).injective ?_, fun z => ?_⟩
  · rw [closureEmbedding_closureRestrictHom]; exact hγ.1 _ (isAlgebraic_closureEmbedding hι hι' u hv hz)
  · rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, closureEmbedding_closureRestrictHom]; exact hγ.2 _

theorem comap_closureEmbedding_valuation_lt_one_iff (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (O' : ValuationSubring Ω') {z : Ω}
    (hz : z ≠ 0) : (O'.comap (closureEmbedding hι hι' u hv)).valuation z < 1 ↔ O'.valuation (closureEmbedding hι hι' u hv z) < 1 := by
  rw [FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ _ hz, FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ _ ((map_ne_zero (closureEmbedding hι hι' u hv)).2 hz), ValuationSubring.mem_comap,
    map_inv₀]

theorem algebraMap_mem_comap_closureEmbedding (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) {O' : ValuationSubring Ω'}
    (hO' : ∀ c : K, algebraMap K Ω' c ∈ O') (c : k) : algebraMap k Ω c ∈ O'.comap (closureEmbedding hι hι' u hv) := by
  rw [ValuationSubring.mem_comap, closureEmbedding_algebraMap₂]; exact hO' _

theorem at_comap_closureEmbedding (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) {O' : ValuationSubring Ω'}
    (hO' : ∀ c : K, algebraMap K Ω' c ∈ O') {a0 : Ω} (ha0 : IsAlgebraic k a0)
    (h : O'.valuation (closureEmbedding hι hι' u hv (tt k Ω) - closureEmbedding hι hι' u hv a0) < 1) :
    IsPlaceOverPoint k (O'.comap (closureEmbedding hι hι' u hv)) a0 := by
  refine ⟨ha0, algebraMap_mem_comap_closureEmbedding hι hι' u hv hO', ?_⟩
  rw [ValuationSubring.mem_nonunits_iff, comap_closureEmbedding_valuation_lt_one_iff hι hι' u hv O' (X_sub_ne_zero_of_isAlgebraic ha0), map_sub]
  exact h

end
end
end AbsoluteGrothendieck.GenusZeroProLGluing
