import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cpt_main : BoundedFamilyUltralimitExists p := by
  classical
  intro U K a B hK ha
  let S : Submodule ℚ_[p] (PadicAlgCl p) := K.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[p] S := hK
  haveI : ProperSpace S := FiniteDimensional.proper ℚ_[p] S
  let a' : ℕ → S := fun t => if h : a t ∈ K then ⟨a t, h⟩ else 0
  have hb : ∀ᶠ t in (U : Filter ℕ), a' t ∈ Metric.closedBall (0 : S) B := by
    refine ha.mono fun t ht => ?_
    simp only [a', dif_pos ht.1, Metric.mem_closedBall, dist_zero_right]
    exact ht.2
  obtain ⟨e, -, he⟩ := (isCompact_closedBall (0 : S) B).ultrafilter_le_nhds (U.map a') (by
    rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact hb)
  rw [Ultrafilter.coe_map] at he
  have h2 : Tendsto (fun t => ((a' t : S) : PadicAlgCl p)) (U : Filter ℕ) (𝓝 (e : PadicAlgCl p)) :=
    (continuous_subtype_val.tendsto e).comp he
  refine ⟨e, e.2, h2.congr' (ha.mono fun t ht => ?_)⟩
  simp only [a', dif_pos ht.1]

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
