import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Tilt.RootsOfUnity

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 WittVector Ideal

noncomputable section

section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [hK : Fact (‖(p : K)‖ = (p : ℝ)⁻¹)] [IsAlgClosed K]

theorem tiltSharp_surjective (y : K) : ∃ x : tiltFractionField₂ p K, tiltSharp p K x = y := by
  rcases le_or_gt ‖y‖ 1 with h | h
  · obtain ⟨a, ha⟩ := exists_untiltToField_eq_of_norm_le_one (p := p) y h
    exact ⟨preTiltInclusion p K a, by rw [tiltSharp_preTiltInclusion, ha]⟩
  · have hy : y ≠ 0 := by rintro rfl; rw [norm_zero] at h; linarith
    have hi : ‖y⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    obtain ⟨a, ha⟩ := exists_untiltToField_eq_of_norm_le_one (p := p) y⁻¹ hi
    exact ⟨(preTiltInclusion p K a)⁻¹, by rw [tiltSharp_inv, tiltSharp_preTiltInclusion, ha, inv_inv]⟩

theorem norm_tiltSharp_add_sub_le (x y : tiltFractionField₂ p K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖tiltSharp p K (x + y) - tiltSharp p K x - tiltSharp p K y‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨a, rfl⟩ := exists_preTiltInclusion_of_norm_tiltSharp_le_one hx
  obtain ⟨b, rfl⟩ := exists_preTiltInclusion_of_norm_tiltSharp_le_one hy
  rw [← map_add, tiltSharp_preTiltInclusion, tiltSharp_preTiltInclusion, tiltSharp_preTiltInclusion, ← hK.out]
  exact s0_add_sub a b

variable (p K)

def tiltOfFractionField : Tilt p K (tiltFractionField₂ p K) where
  norm_p := hK.out
  sharp := tiltSharp p K
  sharp_norm _ := rfl
  sharp_surj := tiltSharp_surjective
  sharp_add := norm_tiltSharp_add_sub_le
  th := tiltTheta p K
  th_le := norm_tiltTheta_le_one
  th_onto := exists_tiltTheta_eq_of_norm_le_one
  th_teich := tiltTheta_teichmuller
  eps := tiltEpsilonRootUnitBall p K
  eps_pow := tiltEpsilonRootUnitBall_succ_pow
  eps_zero := tiltSharp_epsilonRoot_zero
  eps_one := tiltSharp_epsilonRoot_one_ne_one
  th_ker := sum_teichmuller_pow_dvd_of_tiltTheta_eq_zero

end

theorem tiltExistence_holds (p : ℕ) [Fact p.Prime] : TiltExistence p := by
  intro K _ _ _ _ _ hp
  have : Fact (‖(p : K)‖ = (p : ℝ)⁻¹) := ⟨hp⟩
  exact ⟨tiltFractionField₂ p K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨tiltOfFractionField p K⟩⟩

end

end AbsoluteGrothendieck.TiltCurvesLeaf
