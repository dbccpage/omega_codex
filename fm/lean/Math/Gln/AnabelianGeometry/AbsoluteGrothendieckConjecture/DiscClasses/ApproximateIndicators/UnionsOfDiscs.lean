import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.GaussNormBounds

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ : ℝ}

theorem exists_separated_subset_covering (hμ : 0 < μ) (Γ : Finset CC) :
    ∃ Γ' : Finset CC, Γ' ⊆ Γ ∧ AbsoluteGrothendieck.DiscClassDeformation.Far Γ' μ ∧ ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ‖γ - γ'‖ ≤ μ := by
  classical
  induction Γ using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, by simp [AbsoluteGrothendieck.DiscClassDeformation.Far], by simp⟩
  | insert a s ha ih =>
    obtain ⟨T, hT, hF, hc⟩ := ih
    by_cases h : ∃ t ∈ T, ‖a - t‖ ≤ μ
    · refine ⟨T, hT.trans (Finset.subset_insert _ _), hF, ?_⟩
      intro γ hγ
      obtain rfl | hγ := Finset.mem_insert.1 hγ
      · exact h
      · exact hc γ hγ
    · push_neg at h
      refine ⟨insert a T, Finset.insert_subset_insert _ hT, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with hxa | hxT <;> rcases Finset.mem_insert.1 hy with hya | hyT
        · exact absurd (hxa.trans hya.symm) hxy
        · rw [hxa]; exact h y hyT
        · rw [hya, norm_sub_rev]; exact h x hxT
        · exact hF x hxT y hyT hxy
      · intro γ hγ
        obtain rfl | hγ := Finset.mem_insert.1 hγ
        · exact ⟨γ, Finset.mem_insert_self _ _, by simp [hμ.le]⟩
        · obtain ⟨t, ht, htd⟩ := hc γ hγ
          exact ⟨t, Finset.mem_insert_of_mem ht, htd⟩

theorem exists_polynomial_approx_indicator (hμ : 0 < μ) (Γ Γ' : Finset CC) (ε : ℝ)
    (hsep : ∀ γ ∈ Γ, ∀ γ' ∈ Γ', μ < ‖γ - γ'‖) (hε : 0 < ε) :
    ∃ P : CC[X], PLe Γ μ (P - 1) ε ∧ PLe Γ' μ P ε := by
  classical
  obtain ⟨S, -, hF, hc⟩ := exists_separated_subset_covering hμ (Γ ∪ Γ')
  let t : S → CC[X] := fun j => if ∃ γ ∈ Γ, ‖γ - (j : CC)‖ ≤ μ then 1 else 0
  obtain ⟨Q, hQ⟩ := exists_polynomial_discGaussNorm_sub_le (fun j : S => (j : CC)) hμ
    (fun i j hij => hF i i.2 j j.2 (fun h => hij (Subtype.ext h))) t ε hε
  refine ⟨Q, (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun γ hγ => ?_, (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun γ hγ => ?_⟩
  · obtain ⟨σ, hσ, hd⟩ := hc γ (Finset.mem_union_left _ hγ)
    have h1 := hQ ⟨σ, hσ⟩
    have ht : t ⟨σ, hσ⟩ = 1 := if_pos ⟨γ, hγ, hd⟩
    rw [ht] at h1
    exact discGaussNorm_le_of_norm_sub_le hμ γ σ hd _ hε.le h1
  · obtain ⟨σ, hσ, hd⟩ := hc γ (Finset.mem_union_right _ hγ)
    have h1 := hQ ⟨σ, hσ⟩
    have ht : t ⟨σ, hσ⟩ = 0 := by
      refine if_neg ?_
      rintro ⟨g, hg, hgd⟩
      have h2 := hsep g hg γ hγ
      have h3 : ‖g - γ‖ ≤ μ := by
        calc ‖g - γ‖ = ‖(g - σ) + (σ - γ)‖ := by rw [sub_add_sub_cancel]
          _ ≤ max ‖g - σ‖ ‖σ - γ‖ := IsUltrametricDist.norm_add_le_max _ _
          _ ≤ μ := max_le hgd (by rw [norm_sub_rev]; exact hd)
      linarith
    rw [ht, sub_zero] at h1
    exact discGaussNorm_le_of_norm_sub_le hμ γ σ hd _ hε.le h1

end

theorem discIndicatorApproximation_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.Run_Cut p := by
  intro CC _ _ μ _ hμ
  refine ⟨fun Γ P Q B B' hB hB' hP => ⟨?_, ?_, ?_, ?_⟩, fun Γ P => ?_, fun Γ => exists_separated_subset_covering hμ Γ,
    fun Γ Γ' ε h hε => exists_polynomial_approx_indicator hμ Γ Γ' ε h hε⟩
  · intro hQ
    rw [polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ] at hP hQ ⊢
    exact fun γ hγ => (discGaussNorm_add hμ _ _ _).trans (max_le (hP γ hγ) (hQ γ hγ))
  · intro hQ
    rw [polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ] at hP hQ ⊢
    intro γ hγ
    rw [discGaussNorm_mul₂ hμ]
    exact mul_le_mul (hP γ hγ) (hQ γ hγ) (discGaussNorm_nonneg₃ hμ _ _) hB
  · rw [polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ] at hP ⊢
    intro γ hγ
    exact (discGaussNorm_derivative_le hμ γ P).trans (div_le_div_of_nonneg_right (hP γ hγ) hμ.le)
  · intro Γ' hΓ'
    rw [polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ] at hP ⊢
    intro γ' hγ'
    obtain ⟨γ, hγ, hd⟩ := hΓ' γ' hγ'
    exact discGaussNorm_le_of_norm_sub_le hμ γ' γ hd P hB (hP γ hγ)
  · refine ⟨∑ γ ∈ Γ, discGaussNorm γ μ P, Finset.sum_nonneg fun γ _ => discGaussNorm_nonneg₃ hμ _ _,
      (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun γ hγ => ?_⟩
    exact Finset.single_le_sum (f := fun γ => discGaussNorm γ μ P)
      (fun γ _ => discGaussNorm_nonneg₃ hμ _ _) hγ

end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
