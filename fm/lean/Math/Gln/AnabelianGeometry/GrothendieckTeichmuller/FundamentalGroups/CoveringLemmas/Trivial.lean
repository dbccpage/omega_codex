import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

theorem local_trivialization_of_isotopy (hIso : Iso) :
    Triv := by
  intro I _ a
  have hc : ∀ j, Continuous fun z => (a z).1 j := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp a.continuous)
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j l, j ≠ l → ∀ z, δ ≤ ‖(a z).1 j - (a z).1 l‖ := by
    refine eventually_all.2 fun j => eventually_all.2 fun l => eventually_all.2 fun hjl => ?_
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (((hc j).sub (hc l)).norm.continuousOn)
    have hp : 0 < ‖(a z).1 j - (a z).1 l‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hjl ((a z).2 h))
    filter_upwards [eventually_le_nhds hp] with δ hδ y
    exact hδ.trans (hz (mem_univ y))
  obtain ⟨δ, hδ, hδ0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ)).exists
  have h2 : ∀ᶠ R in (atTop : Filter ℝ), ∀ j z, ‖(a z).1 j‖ ≤ R := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc j).norm.continuousOn
    filter_upwards [eventually_ge_atTop ‖(a z).1 j‖] with R hR y
    exact le_trans (hz (mem_univ y)) hR
  obtain ⟨R, hR⟩ := h2.exists
  let f : (unitInterval × unitInterval) × unitInterval → unitInterval × unitInterval :=
    fun y => (y.2 * y.1.1, y.2 * y.1.2)
  have hf : Continuous f := by
    refine Continuous.prodMk ?_ ?_ <;> refine continuous_induced_rng.2 ?_
    · show Continuous fun y : (unitInterval × unitInterval) × unitInterval =>
        (y.2 : ℝ) * (y.1.1 : ℝ)
      fun_prop
    · show Continuous fun y : (unitInterval × unitInterval) × unitInterval =>
        (y.2 : ℝ) * (y.1.2 : ℝ)
      fun_prop
  have f0 : ∀ k, f (k, 0) = 0 := fun k => by ext <;> simp [f]
  have f1 : ∀ k, f (k, 1) = k := fun k => by ext <;> simp [f]
  have f2 : ∀ s, f (0, s) = 0 := fun k => by ext <;> simp [f]
  obtain ⟨Φ, hF, -, g1, g2⟩ := hIso _ I δ (fun y => (a (f y)).1)
    ⟨hδ0, fun z j l h => hδ j l h _, fun z ε hε => eventually_all.2 fun j => by
      have := Metric.tendsto_nhds.1 (((hc j).comp hf).tendsto z) ε hε
      simpa [dist_eq_norm] using this⟩
  have hi : Continuous fun w : (unitInterval × unitInterval) × ℂ =>
      ((w.1, (1 : unitInterval)), w.2) := by fun_prop
  refine ⟨fun k => Φ (k, 1), R + δ / 2, ⟨hF.1.comp hi, hF.2.comp hi⟩, fun w => ?_,
    fun z j => ?_, fun z w hw => ?_⟩
  · exact g2 _ _ _ fun j => Or.inl fun s => by simp only [f2]
  · have := g1 z 1 j
    simpa only [f0, f1] using this
  · refine g2 _ _ _ fun j => Or.inr fun s => ?_
    have := norm_sub_norm_le w ((a (f (z, s))).1 j)
    have := hR j (f (z, s))
    show δ / 2 ≤ ‖w - (a (f (z, s))).1 j‖
    linarith

end PadicSections.GrothendieckTeichmullerTheory.T
