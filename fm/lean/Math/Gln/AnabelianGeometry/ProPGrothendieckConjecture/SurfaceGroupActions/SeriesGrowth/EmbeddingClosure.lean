import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.EmbeddingAlgebraic

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open UniformSpace

theorem exists_isometric_isAlgClosed_extension (k : Type) [NormedField k] [IsUltrametricDist k] [CompleteSpace k] :
    ∃ (E : Type) (_ : NormedField E) (j : k →+* E), IsUltrametricDist E ∧ IsAlgClosed E ∧ ∀ x, ‖j x‖ = ‖x‖ := by
  by_cases ht : ∃ y : k, 1 < ‖y‖
  · letI : NontriviallyNormedField k := ⟨ht⟩
    letI : NormedField (AlgebraicClosure k) := spectralNorm.normedField k (AlgebraicClosure k)
    refine ⟨AlgebraicClosure k, inferInstance, algebraMap k _, ?_, inferInstance, fun x => spectralNorm_extends x⟩
    exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => isNonarchimedean_spectralNorm (K := k) x y
  · push Not at ht
    classical
    letI : NormedField (AlgebraicClosure k) := (AbsoluteValue.trivial : AbsoluteValue (AlgebraicClosure k) ℝ).toNormedField
    have hn : ∀ x : AlgebraicClosure k, ‖x‖ = if x = 0 then 0 else 1 := fun _ => rfl
    refine ⟨AlgebraicClosure k, inferInstance, algebraMap k _, ?_, inferInstance, fun x => ?_⟩
    · refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
      by_cases hx : x = 0
      · rw [hx, zero_add]; exact le_max_right _ _
      · refine le_trans ?_ (le_max_left _ _)
        rw [hn, hn, if_neg hx]
        split_ifs <;> norm_num
    · by_cases hx : x = 0
      · simp [hx]
      · rw [hn, if_neg ((map_ne_zero _).2 hx)]
        exact (norm_eq_one_of_isAlgebraic (k := k) (RingHom.id k) ht hx).symm

theorem normExtendsToAlgClosure_holds : NormExtendsToAlgClosure := by
  intro K _ _ hK
  haveI := isUltrametricDist_completion₄ K
  obtain ⟨E, _, j, _, _, hj⟩ := exists_isometric_isAlgClosed_extension (Completion K)
  letI : Algebra K E := (j.comp (Completion.coeRingHom : K →+* Completion K)).toAlgebra
  let L : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  letI : NormedField (AlgebraicClosure K) := NormedField.induced _ E (L : AlgebraicClosure K →+* E) (L : AlgebraicClosure K →+* E).injective
  have hn : ∀ x, ‖x‖ = ‖L x‖ := fun _ => rfl
  refine ⟨AlgebraicClosure K, inferInstance, algebraMap K _, ?_, inferInstance, ?_, fun x => ?_⟩
  · refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
    rw [hn, hn, hn, map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  · rw [← Cardinal.mk_le_aleph0_iff]
    exact (Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  · rw [hn, L.commutes]
    exact (hj _).trans (Completion.norm_coe x)
end ProPGrothendieck.SeriesGrowthTranscendence
