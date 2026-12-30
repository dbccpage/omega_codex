import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem far_point_holds  :
    Far := by
  intro Z I _ _ a
  have := Fintype.ofFinite I
  have hlt : ∀ z j, ‖(a z).1 j‖ < 1 + ‖(a z).1‖ := fun z j => by
    have := norm_le_pi_norm (a z).1 j
    linarith
  have hc : Continuous fun z => (z, ((1 + ‖(a z).1‖ : ℝ) : ℂ)) :=
    continuous_id.prodMk (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_subtype_val.comp a.continuous).norm))
  have hm : ∀ z, ((1 + ‖(a z).1‖ : ℝ) : ℂ) ∉ Set.range (a z).1 := by
    rintro z ⟨j, hj⟩
    have h := hlt z j
    rw [hj, Complex.norm_real, Real.norm_eq_abs] at h
    exact absurd (le_abs_self _) (not_le.2 h)
  exact ⟨⟨fun z => ⟨(z, ((1 + ‖(a z).1‖ : ℝ) : ℂ)), hm z⟩, hc.subtype_mk _⟩,
    fun z => ⟨rfl, Complex.ofReal_im _, fun j => hlt z j⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.T
