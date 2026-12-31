import Gln.AbcConjecture.NumberFields.Torelli.Curve.Integral.Integrability

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {P : S.C} {a b h k : S.C → ℂ} {p q : ℤ}

theorem intble_iff_local : S.AreaIntegrable h ↔ ∀ P, IntegrableAtFilter (S.rd 1 1 h P) (𝓝 (S.pt P)) := by
  constructor
  · intro hi P
    have hψ := param_loc P
    refine ⟨(chartAt ℂ P).target, (chartAt ℂ P).open_target.mem_nhds (pt_mem P), ?_⟩
    exact (hψ.integrableOn_iff hψ.isOpen.measurableSet subset_rfl h).1 hi.integrableOn
  · intro hl
    have hW : ∀ P, ∃ W : Set S.C, IsOpen W ∧ P ∈ W ∧ IntegrableOn (S.dens h) W S.area := by
      intro P
      obtain ⟨s, hs, hsi⟩ := hl P
      have hψ := param_loc P
      have hO : IsOpen (interior s ∩ (chartAt ℂ P).target) :=
        isOpen_interior.inter (chartAt ℂ P).open_target
      have hOU : interior s ∩ (chartAt ℂ P).target ⊆ (chartAt ℂ P).target := inter_subset_right
      refine ⟨S.loc P '' (interior s ∩ (chartAt ℂ P).target), (hψ.mono hO hOU).isOpen_image,
        ⟨S.pt P, ⟨mem_interior_iff_mem_nhds.2 hs, pt_mem P⟩, loc_pt P⟩, ?_⟩
      exact (hψ.integrableOn_iff hO.measurableSet hOU h).2
        (hsi.mono_set (inter_subset_left.trans interior_subset))
    choose W hWo hPW hWi using hW
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W hWo (fun P _ => mem_iUnion.2 ⟨P, hPW P⟩)
    have : IntegrableOn (S.dens h) (⋃ P ∈ T, W P) S.area := integrableOn_finset_iUnion.2 fun P _ => hWi P
    rw [AreaIntegrable, ← integrableOn_univ]
    exact this.mono_set hT

theorem integralD_pole_local {f : ℂ → ℂ} {c : ℂ} {A : ℝ}
    (hf : ∀ᶠ z in 𝓝[≠] c, ContinuousAt f z ∧ ‖f z‖ ≤ A / ‖z - c‖) :
    IntegrableAtFilter f (𝓝 c) := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ ball c r, z ≠ c → ContinuousAt f z ∧ ‖f z‖ ≤ A / ‖z - c‖ := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hf)
    exact ⟨r, hr, fun z hz hne => h hz hne⟩
  have hs : MeasurableSet (ball c r \ {c}) := measurableSet_ball.diff (measurableSet_singleton c)
  have hFm : AEStronglyMeasurable ((ball c r \ {c}).indicator f) volume := by
    refine (aestronglyMeasurable_indicator_iff hs).2 ?_
    exact ContinuousOn.aestronglyMeasurable (fun z hz => (hball z hz.1 hz.2).1.continuousWithinAt) hs
  have hFb : ∀ z, ‖(ball c r \ {c}).indicator f z‖ ≤ max A 0 * ‖z - c‖ ^ (-1 : ℝ) := by
    intro z
    by_cases hz : z ∈ ball c r \ {c}
    · rw [indicator_of_mem hz, Real.rpow_neg_one, ← div_eq_mul_inv]
      exact (hball z hz.1 hz.2).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [indicator_of_notMem hz, norm_zero]
      exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hGm : AEStronglyMeasurable (fun x => (ball c r \ {c}).indicator f (x + c)) volume :=
    hFm.comp_measurePreserving (measurePreserving_add_right volume c)
  have hG : IntegrableOn (fun x => (ball c r \ {c}).indicator f (x + c)) (ball 0 r) volume := by
    refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1) (C := max A 0)
      (by rw [Complex.finrank_real_complex]; norm_num) (ae_of_all _ fun x => ?_) hGm
    have := hFb (x + c)
    rwa [add_sub_cancel_right] at this
  have hI : Integrable ((ball c r).indicator ((ball c r \ {c}).indicator f)) volume := by
    have h1 := (integrable_indicator_iff measurableSet_ball).2 hG
    have h2 := h1.comp_add_right (-c)
    refine h2.congr (ae_of_all _ fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ ball c r
    · rw [indicator_of_mem hx, indicator_of_mem (show x + -c ∈ ball (0 : ℂ) r by
        simpa [dist_eq_norm, sub_eq_add_neg] using hx)]
      simp
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x + -c ∉ ball (0 : ℂ) r by
        simpa [dist_eq_norm, sub_eq_add_neg] using hx)]
  refine ⟨ball c r, ball_mem_nhds c hr, ?_⟩
  have h3 := (integrable_indicator_iff measurableSet_ball).1 hI
  refine h3.congr_fun_ae ?_
  have hne : ∀ᵐ x ∂(volume.restrict (ball c r)), x ≠ c :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton c))
  filter_upwards [hne, ae_restrict_mem measurableSet_ball] with x hx hxb
  exact indicator_of_mem (show x ∈ ball c r \ {c} from ⟨hxb, hx⟩) f

theorem intble_of_pole (hc : ∀ P, ∃ A, ∀ᶠ z in 𝓝[≠] (S.pt P),
    ContinuousAt (S.rd 1 1 h P) z ∧ ‖S.rd 1 1 h P z‖ ≤ A / ‖z - S.pt P‖) : S.AreaIntegrable h :=
  intble_iff_local.2 fun P => (hc P).elim fun _ hA => integralD_pole_local hA

end Surf
end AbcNumberFields.Torelli
