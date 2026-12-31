import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open Metric Filter Topology
open scoped Classical

theorem P1poly_liouville (M : ℕ) : ∀ (F : ℂ → ℂ) (C : ℝ), Differentiable ℂ F →
    (∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ M) → ∃ P : Polynomial ℂ, ∀ z, F z = P.eval z := by
  induction M with
  | zero =>
    intro F C hF hb
    refine ⟨Polynomial.C (F 0), fun z => ?_⟩
    have hbd : Bornology.IsBounded (Set.range F) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C, ?_⟩
      rintro _ ⟨w, rfl⟩
      simpa using hb w
    rw [Polynomial.eval_C]
    exact hF.apply_eq_apply_of_bounded hbd z 0
  | succ M ih =>
    intro F C hF hb
    have hG : Differentiable ℂ (dslope F 0) := by
      have := (Complex.differentiableOn_dslope (f := F) (s := Set.univ) (c := 0)
        Filter.univ_mem).2 hF.differentiableOn
      exact differentiableOn_univ.1 this
    have hFG : ∀ z, F z = F 0 + z * dslope F 0 z := by
      intro z
      have := sub_smul_dslope F 0 z
      rw [smul_eq_mul, sub_zero] at this
      rw [this]; ring
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hG.continuous.continuousOn
    have hK0 : 0 ≤ max B (2 * max C 0 + ‖F 0‖) :=
      le_trans (by positivity) (le_max_right _ _)
    have hGb : ∀ z, ‖dslope F 0 z‖ ≤ max B (2 * max C 0 + ‖F 0‖) * (1 + ‖z‖) ^ M := by
      intro z
      have hpow : 1 ≤ (1 + ‖z‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg z])
      by_cases hz : ‖z‖ ≤ 1
      · calc ‖dslope F 0 z‖ ≤ B := hB z (mem_closedBall_zero_iff.2 hz)
          _ ≤ max B (2 * max C 0 + ‖F 0‖) := le_max_left _ _
          _ ≤ _ := le_mul_of_one_le_right hK0 hpow
      · rw [not_le] at hz
        have hzpos : 0 < ‖z‖ := by linarith
        have hC' : C ≤ max C 0 := le_max_left _ _
        have hC'0 : 0 ≤ max C 0 := le_max_right _ _
        have hmul : ‖z‖ * ‖dslope F 0 z‖ ≤ ‖F z‖ + ‖F 0‖ := by
          rw [← norm_mul]
          have e : z * dslope F 0 z = F z - F 0 := by rw [hFG z]; ring
          rw [e]; exact norm_sub_le _ _
        have h2 : ‖F z‖ ≤ max C 0 * (1 + ‖z‖) ^ M * (2 * ‖z‖) := by
          calc ‖F z‖ ≤ C * (1 + ‖z‖) ^ (M + 1) := hb z
            _ ≤ max C 0 * (1 + ‖z‖) ^ (M + 1) := by gcongr
            _ = max C 0 * (1 + ‖z‖) ^ M * (1 + ‖z‖) := by ring
            _ ≤ max C 0 * (1 + ‖z‖) ^ M * (2 * ‖z‖) := by gcongr; linarith
        have h3 : ‖F 0‖ ≤ ‖F 0‖ * (1 + ‖z‖) ^ M * ‖z‖ := by
          have h1 : 1 ≤ (1 + ‖z‖) ^ M * ‖z‖ := one_le_mul_of_one_le_of_one_le hpow hz.le
          calc ‖F 0‖ = ‖F 0‖ * 1 := (mul_one _).symm
            _ ≤ ‖F 0‖ * ((1 + ‖z‖) ^ M * ‖z‖) := by gcongr
            _ = _ := by ring
        have h4 : ‖z‖ * ‖dslope F 0 z‖ ≤ ‖z‖ * ((2 * max C 0 + ‖F 0‖) * (1 + ‖z‖) ^ M) := by
          calc ‖z‖ * ‖dslope F 0 z‖ ≤ ‖F z‖ + ‖F 0‖ := hmul
            _ ≤ max C 0 * (1 + ‖z‖) ^ M * (2 * ‖z‖) + ‖F 0‖ * (1 + ‖z‖) ^ M * ‖z‖ :=
              add_le_add h2 h3
            _ = _ := by ring
        calc ‖dslope F 0 z‖ ≤ (2 * max C 0 + ‖F 0‖) * (1 + ‖z‖) ^ M :=
              le_of_mul_le_mul_left h4 hzpos
          _ ≤ _ := by gcongr; exact le_max_right _ _
    obtain ⟨P, hP⟩ := ih (dslope F 0) _ hG hGb
    refine ⟨Polynomial.C (F 0) + Polynomial.X * P, fun z => ?_⟩
    rw [hFG z, hP z]
    simp

theorem P1poly_remove (T : Finset ℂ) : ∀ c : ℂ → ℂ, DifferentiableOn ℂ c (↑T : Set ℂ)ᶜ →
    (∀ s ∈ T, ∃ ε > 0, ∃ B : ℝ, ∀ z ∈ ball s ε \ (↑T : Set ℂ), ‖c z‖ ≤ B) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ∉ (↑T : Set ℂ), F z = c z := by
  refine Finset.induction_on T ?_ ?_
  · intro c hc _
    refine ⟨c, ?_, fun z _ => rfl⟩
    exact differentiableOn_univ.1 (by simpa using hc)
  · intro a T haT ih c hc hb
    obtain ⟨ε, hε, B, hB⟩ := hb a (Finset.mem_insert_self a T)
    have hcoe : ((insert a T : Finset ℂ) : Set ℂ) = insert a (T : Set ℂ) :=
      Finset.coe_insert a T
    have hTc : IsClosed (T : Set ℂ) := T.finite_toSet.isClosed
    have hopen : IsOpen (((insert a T : Finset ℂ) : Set ℂ)ᶜ) :=
      (Finset.finite_toSet _).isClosed.isOpen_compl
    have heq : ∀ z, z ≠ a →
        Function.update c a (limUnder (𝓝[≠] a) c) z = c z := by
      intro z hz
      simp [hz]
    have hs0 : ball a ε ∩ (T : Set ℂ)ᶜ ∈ 𝓝 a :=
      Filter.inter_mem (ball_mem_nhds a hε) (hTc.isOpen_compl.mem_nhds (by simpa using haT))
    have hsub : (ball a ε ∩ (T : Set ℂ)ᶜ) \ {a} ⊆ ((insert a T : Finset ℂ) : Set ℂ)ᶜ := by
      intro w hw
      rw [hcoe]
      rintro (h | h)
      · exact hw.2 h
      · exact hw.1.2 h
    have hdiffA : DifferentiableOn ℂ (Function.update c a (limUnder (𝓝[≠] a) c))
        (ball a ε ∩ (T : Set ℂ)ᶜ) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove hs0 (hc.mono hsub)
        ⟨B, by
          rintro _ ⟨w, hw, rfl⟩
          exact hB w ⟨hw.1.1, hsub hw⟩⟩
    have hc1d : DifferentiableOn ℂ (Function.update c a (limUnder (𝓝[≠] a) c))
        (T : Set ℂ)ᶜ := by
      intro z hz
      by_cases hza : z = a
      · rw [hza]
        exact (hdiffA.differentiableAt hs0).differentiableWithinAt
      · have hz' : z ∈ ((insert a T : Finset ℂ) : Set ℂ)ᶜ := by
          rw [hcoe]; rintro (h | h)
          · exact hza h
          · exact hz h
        have hcz : DifferentiableAt ℂ c z := (hc z hz').differentiableAt (hopen.mem_nhds hz')
        have hev : Function.update c a (limUnder (𝓝[≠] a) c) =ᶠ[𝓝 z] c := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hza] with w hw
          exact heq w hw
        exact (hcz.congr_of_eventuallyEq hev).differentiableWithinAt
    have hb1 : ∀ t ∈ T, ∃ ε > 0, ∃ B : ℝ, ∀ z ∈ ball t ε \ (T : Set ℂ),
        ‖Function.update c a (limUnder (𝓝[≠] a) c) z‖ ≤ B := by
      intro t ht
      obtain ⟨δ, hδ, B', hB'⟩ := hb t (Finset.mem_insert_of_mem ht)
      have hta : t ≠ a := fun h => haT (h ▸ ht)
      refine ⟨min δ (dist t a), lt_min hδ (dist_pos.2 hta), B', ?_⟩
      intro z hz
      have hza : z ≠ a := by
        intro h
        have h1 := hz.1
        rw [h, mem_ball, dist_comm] at h1
        exact lt_irrefl _ (lt_of_lt_of_le h1 (min_le_right _ _))
      rw [heq z hza]
      apply hB'
      refine ⟨ball_subset_ball (min_le_left _ _) hz.1, ?_⟩
      rw [hcoe]; rintro (h | h)
      · exact hza h
      · exact hz.2 h
    obtain ⟨F, hF, hFc⟩ := ih _ hc1d hb1
    refine ⟨F, hF, fun z hz => ?_⟩
    rw [hcoe] at hz
    have hzT : z ∉ (T : Set ℂ) := fun h => hz (Set.mem_insert_of_mem _ h)
    have hza : z ≠ a := fun h => hz (by rw [h]; exact Set.mem_insert _ _)
    rw [hFc z hzT, heq z hza]

end NonPolarizableAndCovers

end
