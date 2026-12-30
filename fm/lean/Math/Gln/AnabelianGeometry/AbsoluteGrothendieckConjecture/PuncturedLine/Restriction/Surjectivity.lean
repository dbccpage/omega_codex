import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.TrivialInertia
import Mathlib.RingTheory.Polynomial.IsIntegral

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000


theorem exists_polynomial_of_isIntegral_of_rational {A B : Type} [Field A] [IsAlgClosed A] [Field B] [Algebra A B] {L L' : Type} [Field L] [Field L']
    [Algebra A[X] L] [Algebra (RatFunc B) L'] (J : L →+* L')
    (hJ : ∀ q : A[X], J (algebraMap A[X] L q) =
      algebraMap (RatFunc B) L' (algebraMap B[X] (RatFunc B) (q.map (algebraMap A B))))
    {w : L} (hw : IsIntegral A[X] w) {f : RatFunc B} (hf : algebraMap (RatFunc B) L' f = J w) :
    ∃ q : A[X], algebraMap A[X] L q = w := by
  obtain ⟨P, hP, h0⟩ := hw
  have e : J.comp (algebraMap A[X] L) = (algebraMap (RatFunc B) L').comp
      ((algebraMap B[X] (RatFunc B)).comp (mapRingHom (algebraMap A B))) := RingHom.ext hJ
  have h1 : P.eval₂ ((algebraMap B[X] (RatFunc B)).comp (mapRingHom (algebraMap A B))) f = 0 := by
    apply (algebraMap (RatFunc B) L').injective
    rw [hom_eval₂, ← e, hf, ← hom_eval₂, h0, map_zero, map_zero]
  have h2 : IsIntegral B[X] f := ⟨P.map (mapRingHom (algebraMap A B)), hP.map _, by rw [eval₂_map]; exact h1⟩
  obtain ⟨Q, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  let _ : Algebra A[X] B[X] := Polynomial.algebra A B
  have h3 : IsIntegral A[X] Q := ⟨P, hP, IsFractionRing.injective B[X] (RatFunc B) (by
    rw [hom_eval₂, map_zero]; exact h1)⟩
  have h4 : Q ∈ lifts (algebraMap A B) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have h5 := h3.coeff n
    exact minpoly.mem_range_of_degree_eq_one A _ (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible h5))
  obtain ⟨q, rfl⟩ := (mem_lifts _).1 h4
  exact ⟨q, J.injective ((hJ q).trans hf)⟩

variable {k : Type} [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

omit [CharZero k] in
theorem bcJ_zero_apply (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') : closureEmbedding hι hι' 0 (one_ne_zero (α := K)) (tt k Ω) = tt K Ω' := by
  rw [closureEmbedding_coordinate, bcS, map_zero, map_one, sub_zero, mul_one]

theorem closureRestrictHom_surjective_geometric (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') {δ : Ω ≃ₐ[RatFunc k] Ω} (hδ : δ ∈ Geo k Ω) :
    ∃ γ ∈ Geo K Ω', closureRestrictHom hι hι' 0 (one_ne_zero (α := K)) γ = δ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := on_cpt (K := K) (Ω := Ω')
  have hal := IsAlgClosure.isAlgebraic (R := RatFunc (AA k Ω)) (K := Ω)
  have := IsAlgClosure.isAlgebraic (R := RatFunc k) (K := Ω)
  refine mem_closed_subgroup_of_fixes_fixedField ((Geo K Ω').map (closureRestrictHom hι hι' 0 (one_ne_zero (α := K))))
    (ge_geo_closed.isCompact.image (continuous_closureRestrictHom hι hι' 0 one_ne_zero)).isClosed fun z hz => ?_
  let _ : Algebra (AA k Ω)[X] Ω := (ev k Ω).toAlgebra
  have : IsScalarTower (AA k Ω)[X] (RatFunc (AA k Ω)) Ω :=
    IsScalarTower.of_algebraMap_eq fun q => (ge_phi_poly k Ω q).symm
  let _ : Algebra (AA k Ω) (AA K Ω') := (constantsToAlgebraicElements hι hι').toAlgebra
  have hz' : IsAlgebraic (AA k Ω)[X] z :=
    (IsFractionRing.isAlgebraic_iff (AA k Ω)[X] (RatFunc (AA k Ω)) Ω).2 (hal.isAlgebraic z)
  obtain ⟨b, hb, hi⟩ := hz'.exists_integral_multiple
  rw [Algebra.smul_def] at hi
  have hfix : ∀ γ ∈ Geo k Ω, ∀ q : (AA k Ω)[X], γ (algebraMap (AA k Ω)[X] Ω q) = algebraMap (AA k Ω)[X] Ω q :=
    fun γ hγ q => by rw [IsScalarTower.algebraMap_apply (AA k Ω)[X] (RatFunc (AA k Ω)) Ω, ge_geo_phi hγ]
  obtain ⟨f, hf⟩ := exists_ratFunc_of_geometric_fixed (K := K) (z := closureEmbedding hι hι' 0 (one_ne_zero (α := K)) (algebraMap (AA k Ω)[X] Ω b * z))
    fun γ hγ => by
      have hg : closureRestrictHom hι hι' 0 (one_ne_zero (α := K)) γ ∈ Geo k Ω := fun w hw =>
        (closureEmbedding hι hι' 0 (one_ne_zero (α := K))).injective (by rw [closureEmbedding_closureRestrictHom]; exact hγ _ (isAlgebraic_closureEmbedding hι hι' _ _ hw))
      rw [← closureEmbedding_closureRestrictHom, map_mul _ (algebraMap (AA k Ω)[X] Ω b), hfix _ hg, hz _ ⟨γ, hγ, rfl⟩]
  obtain ⟨q, hq⟩ := exists_polynomial_of_isIntegral_of_rational (B := AA K Ω') (closureEmbedding hι hι' 0 (one_ne_zero (α := K))) (fun q => by
    rw [ge_phi_poly, IsScalarTower.algebraMap_apply (AA k Ω)[X] (RatFunc (AA k Ω)) Ω, closureEmbedding_algebraMap, bcψ,
      RatFunc.liftRingHom_algebraMap, affineSubstEval, ev, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_map, bcS, map_zero,
      map_one, sub_zero, mul_one]
    rfl) hi hf
  have h1 := hfix δ hδ q
  rw [hq, map_mul, hfix δ hδ] at h1
  exact mul_left_cancel₀ (ge_ev_ne k Ω hb) h1

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
