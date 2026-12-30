import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_max (L : IntermediateField ℚ_[p] ℂ_[p]) (ι : Type) (f : ι → ℂ_[p]) (hL : FiniteDimensional ℚ_[p] L)
    (hf : ∀ m : ι, f m ∈ L ∧ ‖f m‖ ≤ 1) (h0 : f ≠ 0) : ∃ m0 : ι, f m0 ≠ 0 ∧ ∀ m : ι, ‖f m‖ ≤ ‖f m0‖ := by
  obtain ⟨m1, hm1⟩ := Function.ne_iff.1 h0
  have hm1' : 0 < ‖f m1‖ := norm_pos_iff.2 hm1
  let W : Submodule ℚ_[p] ℂ_[p] := Subalgebra.toSubmodule L.toSubalgebra
  have hW : FiniteDimensional ℚ_[p] W := hL
  have hP : ProperSpace W := FiniteDimensional.proper ℚ_[p] W
  let S : Set W := Metric.closedBall 0 1 ∩ {x | ‖f m1‖ ≤ ‖x‖}
  have hS : IsCompact S :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hc : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hl : IsLocallyConstant fun x : S => ‖((x : W) : ℂ_[p])‖ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hx : 0 < ‖((x : W) : ℂ_[p])‖ := hm1'.trans_le x.2.2
    have hcont : Continuous fun y : S => ‖((y : W) : ℂ_[p]) - ((x : W) : ℂ_[p])‖ := by fun_prop
    have hev : ∀ᶠ y : S in nhds x, ‖((y : W) : ℂ_[p]) - ((x : W) : ℂ_[p])‖ < ‖((x : W) : ℂ_[p])‖ :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hx)
    filter_upwards [hev] with y hy
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne
    rw [sub_add_cancel, max_eq_right hy.le] at e
    exact e
  have hfin : ((fun m : ι => ‖f m‖) '' {m : ι | ‖f m1‖ ≤ ‖f m‖}).Finite := by
    refine hl.range_finite.subset ?_
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨⟨⟨f m, (hf m).1⟩, by simpa using (hf m).2, hm⟩, rfl⟩
  obtain ⟨_, ⟨m0, hm0, rfl⟩, hmax⟩ := Set.exists_max_image _ id hfin ⟨_, m1, le_refl ‖f m1‖, rfl⟩
  refine ⟨m0, norm_pos_iff.1 (hm1'.trans_le hm0), fun m => ?_⟩
  rcases le_total ‖f m1‖ ‖f m‖ with h | h
  · exact hmax _ ⟨m, h, rfl⟩
  · exact h.trans hm0
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
