import Mathlib

namespace Grand.Chain.Slope

open MeasureTheory Filter Topology Set

variable {S E : Set ℝ} {F f V g w : ℝ → ℝ}

theorem integrableOn {A B : ℝ} (o : IsOpen S) (c : S.OrdConnected) (d : ∀ t ∈ S, HasDerivWithinAt F (f t) (Ioi t) t)
    (v : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → |F b - F a| ≤ V b - V a) (bd : ∀ t ∈ S, V t ∈ Icc A B) : IntegrableOn f S := by
  have m : MonotoneOn V S := fun a A b B l => sub_nonneg.1 ((abs_nonneg _).trans (v a A b B l))
  have key {a b} (A' : a ∈ S) (B' : b ∈ S) : ∫⁻ t in Ioc a b, ‖f t‖ₑ ≤ .ofReal (B - A) := by
    obtain l | l := le_total b a
    · simp [l]
    have k := m.mono (c.uIcc_subset A' B')
    have le : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖f t‖ ≤ deriv V t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae m.ae_differentiableWithinAt_of_mem] with t i D
      have T := c.out A' B' (Ioc_subset_Icc_self i)
      refine le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (lt_irrefl t)).1 (d t T)).norm
        ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (lt_irrefl t)).1 ((D T).differentiableAt (o.mem_nhds T)).hasDerivAt.hasDerivWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (o.mem_nhds T)] with r (g : t < r) R
      rw [slope_def_field, slope_def_field, norm_div, Real.norm_of_nonneg (sub_pos.2 g).le]
      exact div_le_div_of_nonneg_right (v t T r R g.le) (sub_pos.2 g).le
    refine (lintegral_mono_ae (le.mono fun t h => (ofReal_norm _).ge.trans (ENNReal.ofReal_le_ofReal h))).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal k.intervalIntegrable_deriv.1 (le.mono fun _ => (norm_nonneg _).trans), ← intervalIntegral.integral_of_le l]
    have := k.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.2 (m A' B' l))] at this
    exact ENNReal.ofReal_le_ofReal (this.2.trans (sub_le_sub (bd b B').2 (bd a A').1))
  refine ⟨(measurable_derivWithin_Ioi F).aestronglyMeasurable.congr (ae_restrict_of_forall_mem o.measurableSet fun t T => (d t T).derivWithin (uniqueDiffWithinAt_Ioi t)), ?_⟩
  have cover : S ⊆ ⋃ p : {p : ℚ × ℚ // (p.1 : ℝ) ∈ S ∧ (p.2 : ℝ) ∈ S}, Ioc (p.1.1 : ℝ) p.1.2 := fun t T => by
    obtain ⟨l, u, i, s⟩ := mem_nhds_iff_exists_Ioo_subset.1 (o.mem_nhds T)
    obtain ⟨a, A⟩ := exists_rat_btwn i.1
    obtain ⟨b, B⟩ := exists_rat_btwn i.2
    exact mem_iUnion.2 ⟨⟨(a, b), s ⟨A.1, A.2.trans i.2⟩, s ⟨i.1.trans B.1, B.2⟩⟩, A.2, B.1.le⟩
  refine (lintegral_mono_set cover).trans_lt ?_
  rw [setLIntegral_iUnion_of_directed]
  · exact (iSup_le fun p => key p.2.1 p.2.2).trans_lt ENNReal.ofReal_lt_top
  exact fun p q => ⟨⟨(min p.1.1 q.1.1, max p.1.2 q.1.2), min_rec' (fun a : ℚ => (a : ℝ) ∈ S) p.2.1 q.2.1, max_rec' (fun a : ℚ => (a : ℝ) ∈ S) p.2.2 q.2.2⟩,
    Ioc_subset_Ioc (by simp) (by simp), Ioc_subset_Ioc (by simp) (by simp)⟩

theorem change (m : MeasurableSet S) (e : E.Countable) (i : InjOn g S) (d : ∀ t ∈ S \ E, HasDerivAt g (w t) t) (f : ℝ → ℝ) :
    ∫ t in g '' S, f t = ∫ t in S, |w t| * f (g t) ∧ (IntegrableOn f (g '' S) ↔ IntegrableOn (fun t => |w t| * f (g t)) S) := by
  have a : volume.restrict (S \ E) = volume.restrict S := Measure.restrict_congr_set (sdiff_null_ae_eq_self (e.measure_zero _))
  have b : volume.restrict (g '' (S \ E)) = volume.restrict (g '' S) :=
    Measure.restrict_congr_set (i.image_sdiff ▸ sdiff_null_ae_eq_self (((e.mono inter_subset_right).image g).measure_zero _))
  unfold IntegrableOn
  rw [← a, ← b]
  exact ⟨integral_image_eq_integral_abs_deriv_smul (m.diff e.measurableSet) (fun t T => (d t T).hasDerivWithinAt) (i.mono sdiff_subset) f,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (m.diff e.measurableSet) (fun t T => (d t T).hasDerivWithinAt) (i.mono sdiff_subset) f⟩

end Grand.Chain.Slope
