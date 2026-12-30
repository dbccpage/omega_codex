import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.Statement
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.CyclotomicNorms
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.RootOfUnityGenerator
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem inertiaFixedNormMemBase_of (hAx : AxLemma₄) : InertiaFixedNormMemBase := by
  intro l _ k y hy
  by_cases hy0 : y = 0
  · exact ⟨0, k.1.zero_mem, by rw [hy0]⟩
  set R : Set ℂ_[l] := {z | ∃ n, 0 < n ∧ ¬ l ∣ n ∧ z ^ n = 1} with hR
  set K : IntermediateField ℚ_[l] ℂ_[l] := IntermediateField.adjoin ℚ_[l] ((k.1 : Set ℂ_[l]) ∪ R) with hK
  have hKalg : Algebra.IsAlgebraic ℚ_[l] K := by
    refine IntermediateField.isAlgebraic_adjoin fun z hz => ?_
    rcases hz with hz | ⟨n, hn, -, hzn⟩
    · have := k.2
      exact (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : k.1))).1 (Algebra.IsIntegral.isIntegral _)
    · exact ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hzn]⟩
  have hfix : ∀ σ : Au l, Iso σ → (∀ a ∈ K, σ a = a) → σ y = y := by
    intro σ hσ hσK
    refine hy σ ⟨⟨hσ, fun a ha => hσK a (IntermediateField.subset_adjoin _ _ (Or.inl ha))⟩, fun c' hc' => ?_⟩
    have := norm_pow_sub_lt_one_of_rootsOfUnity σ hσ 0 (fun ζ N hN hlN hζ => by
      rw [pow_zero, pow_one]
      exact hσK ζ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨N, hN, hlN, hζ⟩))) c' hc'
    simpa using this
  obtain ⟨c, hc⟩ := hAx l
  have hyp := norm_pos_iff.2 hy0
  set Δ := ‖y‖ / (2 * (|c| + 1)) with hΔ
  have hΔ0 : 0 < Δ := div_pos hyp (by positivity)
  obtain ⟨y', hy'K, hyy'⟩ := hc K hKalg y Δ hΔ0 fun σ hσ hσK => by
    rw [hfix σ hσ hσK, sub_self, norm_zero]; exact hΔ0.le
  have hlt : ‖y - y'‖ < ‖y‖ := by
    refine hyy'.trans_lt ((mul_le_mul_of_nonneg_right (le_abs_self c) hΔ0.le).trans_lt ?_)
    rw [hΔ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  have hnorm : ‖y'‖ = ‖y‖ := by
    have h1 : ‖y‖ ≤ max ‖y - y'‖ ‖y'‖ := by
      have := IsUltrametricDist.norm_add_le_max (y - y') y'
      rwa [sub_add_cancel] at this
    have h2 : ‖y'‖ ≤ max ‖y‖ ‖y - y'‖ := by
      have := padicComplex_norm_sub_le_max₅ y (y - y')
      rwa [sub_sub_cancel] at this
    refine le_antisymm (h2.trans (max_le le_rfl hlt.le)) ?_
    rcases le_max_iff.1 h1 with h | h
    · exact absurd h (not_le.2 hlt)
    · exact h
  obtain ⟨T, hTS, hy'T⟩ := IntermediateField.exists_finset_of_mem_adjoin hy'K
  obtain ⟨N, hN, hlN, hTN⟩ := exists_common_order_mem_or_pow_eq_one k T hTS
  obtain ⟨ζ, hζ, hgen⟩ := exists_rootOfUnity_generator_padicComplex (l := l) hN
  have hζi : IsIntegral k.1 ζ := ⟨X ^ N - 1, monic_X_pow_sub_C 1 hN.ne', by simp [hζ]⟩
  have hTL : IntermediateField.adjoin ℚ_[l] (T : Set ℂ_[l]) ≤
      (IntermediateField.adjoin k.1 {ζ}).restrictScalars ℚ_[l] := by
    refine IntermediateField.adjoin_le_iff.2 fun t ht => ?_
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rcases hTN t ht with h | h
    · exact IntermediateField.algebraMap_mem _ (⟨t, h⟩ : k.1)
    · obtain ⟨m, rfl⟩ := hgen t h
      exact pow_mem (IntermediateField.mem_adjoin_simple_self k.1 ζ) m
  have hy'L : y' ∈ IntermediateField.adjoin k.1 {ζ} :=
    (IntermediateField.mem_restrictScalars _).1 (hTL hy'T)
  have hy'A : y' ∈ Algebra.adjoin k.1 {ζ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζi.isAlgebraic]
    exact hy'L
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'A
  obtain ⟨p, hp⟩ := hy'A
  obtain ⟨a, ha, hpa⟩ := exists_norm_aeval_rootOfUnity_eq hAx k hN hlN hζ p
  refine ⟨a, ha, ?_⟩
  rw [← hnorm, ← hpa]
  exact congrArg norm hp.symm
end PadicSections.G.LocalCurveModels
