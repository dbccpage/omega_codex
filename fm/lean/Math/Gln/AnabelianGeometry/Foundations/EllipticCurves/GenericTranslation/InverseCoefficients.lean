import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.InverseCoefficients
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.RationalInverse
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem LtL_U2E_P_p2 : ProductCoefficientBound := by
  intro r S K _ _ L a b A B ρ hρ ha hb hA hB j i hi
  have ha1 : ∀ j i, ‖L.co a j i‖ ≤ 1 := fun j i => (L.nr a 1 zero_le_one).1 ha j i
  have hb1 : ∀ j i, ‖L.co b j i‖ ≤ 1 := fun j i => (L.nr b 1 zero_le_one).1 hb j i
  exact (norm_coeff_mul_le_and_leading_sub_le L a b ha1 hb1 j (A j) (B j) ρ hρ (hA j) (hB j)).1 i hi

theorem LtL_U2E_P_p1 : InverseCoefficientBound := by
  intro r S K _ _ L w v N ρ hρ hN hw1 hwl hwv hv j i0 hi0
  haveI := L.ul.1
  have hv1 : ∀ j i, ‖L.co v j i‖ ≤ 1 := fun j i => (L.nr v 1 zero_le_one).1 hv j i
  by_contra hcon
  push_neg at hcon
  have hcoeffNormPos : 0 < ‖L.co v j i0‖ := lt_of_le_of_lt hρ hcon
  have ht := ((L.rg (L.co v)).1 ⟨v, rfl⟩).2 j
  obtain ⟨T, hT⟩ := Filter.eventually_atBot.1
    (ht.eventually (Metric.ball_mem_nhds (0 : S) (half_pos hcoeffNormPos)))
  have hT' : ∀ i ≤ T, ‖L.co v j i‖ < ‖L.co v j i0‖ / 2 := fun i hi => by
    have := hT i hi
    simpa [Metric.mem_ball, dist_zero_right] using this
  have hTi0 : T < i0 := by
    by_contra h
    push_neg at h
    have := hT' i0 h
    linarith
  have hi0F : i0 ∈ Finset.Ico T (-N j) := Finset.mem_Ico.2 ⟨hTi0.le, hi0⟩
  obtain ⟨im, himF, himax⟩ := (Finset.Ico T (-N j)).exists_max_image (fun i => ‖L.co v j i‖) ⟨i0, hi0F⟩
  have hM1M : ‖L.co v j i0‖ ≤ ‖L.co v j im‖ := himax i0 hi0F
  have hall : ∀ i, i < -N j → ‖L.co v j i‖ ≤ ‖L.co v j im‖ := by
    intro i hi
    by_cases hTi : T ≤ i
    · exact himax i (Finset.mem_Ico.2 ⟨hTi, hi⟩)
    · push_neg at hTi
      have := hT' i hTi.le
      linarith
  have hbd : ∃ b, ∀ i, (i < -N j ∧ ‖L.co v j i‖ = ‖L.co v j im‖) → b ≤ i := ⟨T, fun i hi => by
    by_contra h
    push_neg at h
    have := hT' i h.le
    linarith [hi.2]⟩
  obtain ⟨k0, ⟨hk0, hk0M⟩, hmin⟩ := Int.exists_least_of_bdd hbd ⟨im, (Finset.mem_Ico.1 himF).2, rfl⟩
  have hfin : ∃ θ, θ < ‖L.co v j im‖ ∧ ∀ i, i < k0 → ‖L.co v j i‖ ≤ θ := by
    by_cases hG : (Finset.Ico T k0).Nonempty
    · obtain ⟨ig, higG, hgmax⟩ := (Finset.Ico T k0).exists_max_image (fun i => ‖L.co v j i‖) hG
      have h1 := Finset.mem_Ico.1 higG
      refine ⟨max (‖L.co v j ig‖) (‖L.co v j i0‖ / 2), max_lt ?_ (by linarith), fun i hi => ?_⟩
      · have hle := hall ig (by omega)
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (hmin ig ⟨by omega, h⟩) (by omega)
      · by_cases hTi : T ≤ i
        · exact le_max_of_le_left (hgmax i (Finset.mem_Ico.2 ⟨hTi, hi⟩))
        · push_neg at hTi
          exact le_max_of_le_right (hT' i hTi.le).le
    · refine ⟨‖L.co v j i0‖ / 2, by linarith, fun i hi => ?_⟩
      have : i < T := by
        by_contra h
        push_neg at h
        exact hG ⟨i, Finset.mem_Ico.2 ⟨h, hi⟩⟩
      exact (hT' i this.le).le
  obtain ⟨θ, hθM, hθ⟩ := hfin
  have hn0 : N j + k0 ≠ 0 := by omega
  have hs := L.mu w v j (N j + k0)
  rw [hwv, laurent_coeff_one L, if_neg hn0] at hs
  have h2 := hs.sub (hasSum_ite_eq (N j) (L.co w j (N j) * L.co v j (N j + k0 - N j)))
  have hθ0 : 0 ≤ max θ ρ := le_trans hρ (le_max_right _ _)
  have hb := norm_le_of_hasSum_ultrametric₂ h2 hθ0 (fun k => by
    by_cases hk : k = N j
    · subst hk
      simp [hθ0]
    · rw [if_neg hk, sub_zero]
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [mul_comm]
        exact (norm_mul_le_of_le_one_of_le₄ (hv1 j _) (hwl j k hk)).trans (le_max_right _ _)
      · exact (norm_mul_le_of_le_one_of_le₄ (hw1 j k) (hθ _ (by omega))).trans (le_max_left _ _))
  rw [zero_sub, norm_neg, norm_mul, hN j, one_mul, show N j + k0 - N j = k0 by omega, hk0M] at hb
  have : max θ ρ < ‖L.co v j im‖ := max_lt hθM (lt_of_lt_of_le hcon hM1M)
  linarith

end PadicSections.G.LocalCurveModels
