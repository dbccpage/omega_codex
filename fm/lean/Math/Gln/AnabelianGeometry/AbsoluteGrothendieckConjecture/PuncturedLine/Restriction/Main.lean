import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.Surjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.RestrictionAtFinitePoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.RestrictionAtInfinity

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

theorem exists_lift_inertia_outside (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') {m : ℕ} {y : Fin m → k} {δ : Ω ≃ₐ[RatFunc k] Ω} (h : Out k y δ) :
    ∃ γ : Ω' ≃ₐ[RatFunc K] Ω', Out K (fun c : Fin m => algebraMap k K (y c)) γ ∧
      ∃ g ∈ Geo k Ω, closureRestrictHom hι hι' 0 (one_ne_zero (α := K)) γ = g * δ * g⁻¹ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := on_cpt (K := K) (Ω := Ω')
  have := IsAlgClosure.isAlgebraic (R := RatFunc k) (K := Ω)
  obtain ⟨O, a, hO, ha, hI⟩ := h
  obtain ⟨O', hO'⟩ := exists_place_at_point (isAlgebraic_closureEmbedding hι hι' 0 (one_ne_zero (α := K)) hO.1)
  obtain ⟨ζ, hζ⟩ := exists_primitiveRootSystem (K := k) (Ω := Ω)
  have hζ' : ∀ M : ℕ+, IsPrimitiveRoot (closureEmbedding hι hι' 0 (one_ne_zero (α := K)) (ζ M)) (M : ℕ) := fun M =>
    (hζ.1 M).map_of_injective (RingHom.injective _)
  obtain ⟨ν, hν, hr⟩ := ge_can K Ω' O' _ _ hO' hζ' fun M N => by rw [← map_pow, hζ.2]
  have h1 : IsPlaceOverPoint k (O'.comap (closureEmbedding hι hι' 0 (one_ne_zero (α := K)))) a :=
    at_comap_closureEmbedding hι hι' _ _ hO'.2.1 hO.1 (by rw [bcJ_zero_apply]; exact (ValuationSubring.mem_nonunits_iff _).1 hO'.2.2)
  obtain ⟨g, hg, hgO⟩ := exists_geometric_conj_places_at_point hO h1
  have h2 := (canonical_generator_generates_inertia k Ω _ a _ ζ h1 (inertia_closureRestrictHom hι hι' _ _ hν) hζ.1 (fun M r e =>
    (closureEmbedding hι hι' 0 (one_ne_zero (α := K))).injective (by
      rw [closureEmbedding_closureRestrictHom, map_mul]
      exact hr M _ (by rw [← map_pow, e, map_sub, bcJ_zero_apply]))) _).1 (inertia_conj_geometric hg hgO hI)
  rw [← SetLike.mem_coe, closedCyclic_map_eq_image _ (continuous_closureRestrictHom hι hι' _ _)] at h2
  obtain ⟨γ, h3, h4⟩ := h2
  refine ⟨γ, ⟨O', _, hO', fun c e => ha c ?_, inertia_of_mem_cy hν h3⟩, g, hg, h4⟩
  exact (closureEmbedding hι hι' 0 (one_ne_zero (α := K))).injective (by rw [e, closureEmbedding_algebraMap₂])

theorem line_restriction : Res_Cut := by
  intro k _ _ Ω _ _ _ _ _ ι K _ _ Ω' _ _ _ _ _ ι' hι hι'
  refine ⟨closureEmbedding hι hι' 0 (one_ne_zero (α := K)), closureRestrictHom hι hι' 0 (one_ne_zero (α := K)),
    ⟨closureEmbedding_embedding hι hι' _ _, bcJ_zero_apply hι hι', closureEmbedding_closureRestrictHom hι hι' _ _, continuous_closureRestrictHom hι hι' _ _, fun γ hγ w hw => ?_,
      fun δ hδ => closureRestrictHom_surjective_geometric hι hι' hδ⟩,
    ⟨?_, fun m y δ h => exists_lift_inertia_outside hι hι' h, fun O γ h => inertia_closureRestrictHom hι hι' _ _ h, fun O a h => ?_, fun O h => ?_,
      fun ε a ν h => can_closureRestrictHom hι hι' _ _ ε (by rw [sub_zero, mul_one]) h, fun ε ν h => canI_closureRestrictHom hι hι' _ _ ε h⟩⟩
  · exact (closureEmbedding hι hι' 0 (one_ne_zero (α := K))).injective (by rw [closureEmbedding_closureRestrictHom]; exact hγ _ (isAlgebraic_closureEmbedding hι hι' _ _ hw))
  · rintro m y γ ⟨O', a, hO, ha, hγ⟩
    by_cases hb : ∃ a0 : Ω, IsAlgebraic k a0 ∧
        closureEmbedding hι hι' 0 (one_ne_zero (α := K)) a0 = (a - algebraMap K Ω' 0) * algebraMap K Ω' 1
    · obtain ⟨a0, h0, h1⟩ := hb
      rw [map_zero, map_one, sub_zero, mul_one] at h1
      refine Or.inr ⟨_, a0, at_comap_closureEmbedding hι hι' _ _ hO.2.1 h0 ?_, fun c hc' => ha c ?_, inertia_closureRestrictHom hι hι' _ _ hγ⟩
      · rw [bcJ_zero_apply, h1]
        exact (ValuationSubring.mem_nonunits_iff _).1 hO.2.2
      · rw [← h1, hc', closureEmbedding_algebraMap₂]
    · exact Or.inl (closureRestrictHom_eq_one_of_not_over hι hι' _ _ hO hγ hb)
  · refine at_comap_closureEmbedding hι hι' _ _ h.2.1 (isAlgebraic_algebraMap a) ?_
    rw [bcJ_zero_apply, closureEmbedding_algebraMap₂]
    exact (ValuationSubring.mem_nonunits_iff _).1 h.2.2
  · refine ⟨algebraMap_mem_comap_closureEmbedding hι hι' _ _ h.1, fun hm => h.2 ?_⟩
    rw [ValuationSubring.mem_comap, bcJ_zero_apply] at hm
    exact hm

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
