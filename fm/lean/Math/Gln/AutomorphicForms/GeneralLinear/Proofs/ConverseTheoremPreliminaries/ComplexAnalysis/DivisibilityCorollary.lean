import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists

noncomputable section
namespace GeneralLinearForms.Proofs₂.DivisibilityCorollary
open GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : DivisorSupportSeparatedPoints := by
  intro A _ ρ h G hρ hG
  have hne : G.support.Nonempty := Finsupp.support_nonempty_iff.2 hG
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image G.support (fun p => h p.2) hne
  obtain ⟨p', hp', hmin⟩ := Finset.exists_min_image G.support (fun p => h p.2) hne
  have zmax : ∀ z : ℤ × A, h p.2 < h z.2 → G z = 0 := by
    intro z hz
    by_contra hc
    exact absurd (hmax z (Finsupp.mem_support_iff.2 hc)) (not_le.2 hz)
  have zmin : ∀ z : ℤ × A, h z.2 < h p'.2 → G z = 0 := by
    intro z hz
    by_contra hc
    exact absurd (hmin z (Finsupp.mem_support_iff.2 hc)) (not_le.2 hz)
  refine ⟨(p.1, p.2 + ρ), (p'.1, p'.2 - ρ), ?_, ?_, ?_⟩
  · have e1 : G (p.1, p.2 + ρ + ρ) = 0 := zmax _ (by simp only [map_add, hρ]; linarith)
    have e2 : G (p.1 - 1, p.2 + ρ) = 0 := zmax _ (by simp only [map_add, hρ]; linarith)
    have e3 : G (p.1 + 1, p.2 + ρ) = 0 := zmax _ (by simp only [map_add, hρ]; linarith)
    simp only [bx, e1, e2, e3, add_sub_cancel_right, add_zero, sub_zero]
    exact Finsupp.mem_support_iff.1 hp
  · have e1 : G (p'.1, p'.2 - ρ - ρ) = 0 := zmin _ (by simp only [map_sub, hρ]; linarith)
    have e2 : G (p'.1 - 1, p'.2 - ρ) = 0 := zmin _ (by simp only [map_sub, hρ]; linarith)
    have e3 : G (p'.1 + 1, p'.2 - ρ) = 0 := zmin _ (by simp only [map_sub, hρ]; linarith)
    simp only [bx, e1, e2, e3, sub_add_cancel, zero_add, sub_zero]
    exact Finsupp.mem_support_iff.1 hp'
  · have := hmin p hp
    simp only [map_add, map_sub, hρ]
    linarith

end GeneralLinearForms.Proofs₂.DivisibilityCorollary
