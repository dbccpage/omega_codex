import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.AnnulusSplitting.CauchyFormula

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusSplitting
open Metric
noncomputable section

theorem sa_split : AdditiveSplittingAnnulus := by
  intro E _ _ _ r R hr hrR f hf
  obtain ⟨hfd, C, hC⟩ := hf
  obtain ⟨d, hd, hR⟩ : ∃ d : ℝ, 0 < d ∧ R = r + 4 * d := ⟨(R - r) / 4, by linarith, by ring⟩
  have hlo : ∀ s : ℝ, IsOpen {w : ℂ | s < ‖w‖} := fun s => isOpen_lt continuous_const continuous_norm
  have hhi : ∀ s : ℝ, IsOpen {w : ℂ | ‖w‖ < s} := fun s => isOpen_lt continuous_norm continuous_const
  have hU : IsOpen (ball (0 : ℂ) R ∩ Out r) := isOpen_ball.inter (hlo r)
  have hmem : ∀ w : ℂ, r < ‖w‖ → ‖w‖ < R → w ∈ ball (0 : ℂ) R ∩ Out r := fun w h1 h2 =>
    ⟨mem_ball_zero_iff.2 h2, h1⟩
  have hsph : ∀ ρ : ℝ, r < ρ → ρ < R → sphere (0 : ℂ) ρ ⊆ ball (0 : ℂ) R ∩ Out r := fun ρ h1 h2 w hw => by
    have : ‖w‖ = ρ := by simpa using hw
    exact hmem w (this ▸ h1) (this ▸ h2)
  have hsa := hsph (r + d) (by linarith) (by linarith)
  have hsb := hsph (r + 3 * d) (by linarith) (by linarith)
  have hj := sa_jump _ (r + d) (r + 3 * d) f (by linarith) hU
    (fun w h1 h2 => hmem w (by linarith) (by linarith)) hfd
  have hda := sa_diff (r + d) C f (by linarith) (hfd.continuousOn.mono hsa) fun w hw => hC w (hsa hw)
  have hdb := sa_diff (r + 3 * d) C f (by linarith) (hfd.continuousOn.mono hsb) fun w hw => hC w (hsb hw)
  have hba := sa_bound (r + d) C d f (by linarith) hd fun w hw => hC w (hsa hw)
  have hbb := sa_bound (r + 3 * d) C d f (by linarith) hd fun w hw => hC w (hsb hw)
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℂ → E, (∀ z : ℂ, ‖z‖ < r + 3 * d → l z = saI (r + 3 * d) f z) ∧
      ∀ z : ℂ, r + d < ‖z‖ → l z = f z + saI (r + d) f z := by
    refine ⟨fun z => if ‖z‖ < r + 3 * d then saI (r + 3 * d) f z else f z + saI (r + d) f z,
      fun z hz => if_pos hz, fun z hz => ?_⟩
    by_cases h : ‖z‖ < r + 3 * d
    · exact (if_pos h).trans (sub_eq_iff_eq_add.1 (hj z hz h))
    · exact if_neg h
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℂ → E, (∀ z : ℂ, r + d < ‖z‖ → q z = -saI (r + d) f z) ∧
      ∀ z : ℂ, ‖z‖ < r + 3 * d → q z = f z - saI (r + 3 * d) f z := by
    refine ⟨fun z => if r + d < ‖z‖ then -saI (r + d) f z else f z - saI (r + 3 * d) f z,
      fun z hz => if_pos hz, fun z hz => ?_⟩
    by_cases h : r + d < ‖z‖
    · refine (if_pos h).trans ?_
      rw [← hj z h hz]
      abel
    · exact if_neg h
  refine ⟨l, q, ⟨fun z hz => ?_, max ((r + 3 * d) * (d⁻¹ * C)) (C + (r + d) * (d⁻¹ * C)), fun z hz => ?_⟩,
    ⟨fun z hz => ?_, max ((r + d) * (d⁻¹ * C)) (C + (r + 3 * d) * (d⁻¹ * C)), fun z hz => ?_⟩, fun z _ => ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    have hz' : ‖z‖ < R := mem_ball_zero_iff.1 hz
    by_cases h : ‖z‖ < r + 3 * d
    · refine (hdb z h.ne).congr_of_eventuallyEq ?_
      filter_upwards [(hhi _).mem_nhds h] with w hw using hl1 w hw
    · have h' : r + d < ‖z‖ := by linarith
      refine ((hfd.differentiableAt (hU.mem_nhds (hmem z (by linarith) hz'))).fun_add
        (hda z h'.ne')).congr_of_eventuallyEq ?_
      filter_upwards [(hlo _).mem_nhds h'] with w hw using hl2 w hw
  · have hz' : ‖z‖ < R := mem_ball_zero_iff.1 hz
    by_cases h : ‖z‖ ≤ r + 2 * d
    · rw [hl1 z (by linarith)]
      exact le_max_of_le_left (hbb z (le_abs.2 (Or.inr (by linarith))))
    · rw [hl2 z (by linarith)]
      exact le_max_of_le_right ((norm_add_le _ _).trans (add_le_add (hC z (hmem z (by linarith) hz'))
        (hba z (le_abs.2 (Or.inl (by linarith))))))
  · refine DifferentiableAt.differentiableWithinAt ?_
    have hz' : r < ‖z‖ := hz
    by_cases h : r + d < ‖z‖
    · refine (hda z h.ne').fun_neg.congr_of_eventuallyEq ?_
      filter_upwards [(hlo _).mem_nhds h] with w hw using hq1 w hw
    · have h' : ‖z‖ < r + 3 * d := by linarith
      refine ((hfd.differentiableAt (hU.mem_nhds (hmem z hz' (by linarith)))).fun_sub
        (hdb z h'.ne)).congr_of_eventuallyEq ?_
      filter_upwards [(hhi _).mem_nhds h'] with w hw using hq2 w hw
  · have hz' : r < ‖z‖ := hz
    by_cases h : r + 2 * d ≤ ‖z‖
    · rw [hq1 z (by linarith), norm_neg]
      exact le_max_of_le_left (hba z (le_abs.2 (Or.inl (by linarith))))
    · rw [hq2 z (by linarith)]
      exact le_max_of_le_right ((norm_sub_le _ _).trans (add_le_add (hC z (hmem z hz' (by linarith)))
        (hbb z (le_abs.2 (Or.inr (by linarith))))))
  · by_cases h : r + d < ‖z‖
    · rw [hl2 z h, hq1 z h]
      abel
    · rw [hl1 z (by linarith), hq2 z (by linarith)]
      abel

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusSplitting
