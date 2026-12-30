import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Hodge
open Metric Set MeasureTheory
open Complex (I)
open scoped Real

theorem integral_le_of_hasDerivAt {F F' : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ r ∈ Icc 0 ρ, ∀ θ, HasDerivAt (F · θ) (F' r θ) r)
    (cont : ∀ r ∈ Icc 0 ρ, ∀ θ, ContinuousAt (fun p : ℝ × ℝ => F' p.1 p.2) (r, θ))
    (h : ∀ r ∈ Ioc 0 ρ, ∫ θ in 0..2 * π, F' r θ ≤ 0) : ∫ θ in 0..2 * π, F ρ θ - F 0 θ ≤ 0 := by
  have ftc (θ) : ∫ r in 0..ρ, F' r θ = F ρ θ - F 0 θ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hF r (uIcc_of_le hρ ▸ hr) θ) <|
      ContinuousOn.intervalIntegrable_of_Icc hρ fun r hr =>
        ((cont r hr θ).comp (f := fun r => (r, θ)) (by fun_prop)).continuousWithinAt
  simp only [← ftc, intervalIntegral.integral_of_le hρ,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at h ⊢
  rw [← integral_integral_swap]
  · exact setIntegral_nonpos measurableSet_Ioc h
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) fun p hp =>
    (cont p.1 hp.1 p.2).continuousWithinAt).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem circleAverage_le {u : ℂ → ℝ} {z : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (smooth : ∀ w ∈ closedBall z ρ, ContDiffAt ℝ 2 u w)
    (h : ∀ w ∈ closedBall z ρ, ∀ v,
      fderiv ℝ (fderiv ℝ u) w v v + fderiv ℝ (fderiv ℝ u) w (I * v) (I * v) ≤ 0) :
    Real.circleAverage u z ρ ≤ u z := by
  set u₁ := fderiv ℝ u
  set u₂ := fderiv ℝ u₁
  obtain ⟨e, he⟩ : ∃ e, circleMap 0 1 = e := ⟨_, rfl⟩
  have polar (r θ) : circleMap z r θ = z + r • e θ := by simp [← he, circleMap]
  have mem {r} (hr : r ∈ Icc 0 ρ) (θ) : z + r • e θ ∈ closedBall z ρ :=
    polar r θ ▸ closedBall_subset_closedBall hr.2 (circleMap_mem_closedBall z hr.1 θ)
  have s₁ {r} (hr : r ∈ Icc 0 ρ) (θ) : ContDiffAt ℝ 1 u₁ (z + r • e θ) :=
    (smooth _ (mem hr θ)).fderiv_right le_rfl
  have ce : Continuous e := he ▸ continuous_circleMap 0 1
  have de (θ) : HasDerivAt e (I * e θ) θ := by
    simpa only [he, mul_comm I] using hasDerivAt_circleMap 0 1 θ
  have dr (r θ : ℝ) : HasDerivAt (fun r : ℝ => z + r • e θ) (e θ) r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (e θ)).const_add z
  have cp (p) : ContinuousAt (fun p : ℝ × ℝ => z + p.1 • e p.2) p := by fun_prop
  have c₁ {r} (hr : r ∈ Icc 0 ρ) (θ) :
      ContinuousAt (fun p : ℝ × ℝ => u₁ (z + p.1 • e p.2) (e p.2)) (r, θ) :=
    ((s₁ hr θ).continuousAt.comp_of_eq (cp (r, θ)) rfl).clm_apply ce.snd'.continuousAt
  have c₂ {a : ℝ → ℂ} (ha : Continuous a) {r} (hr : r ∈ Icc 0 ρ) (θ) :
      ContinuousAt (fun p : ℝ × ℝ => p.1 * u₂ (z + p.1 • e p.2) (a p.2) (a p.2)) (r, θ) :=
    continuousAt_fst.mul <| ((((s₁ hr θ).continuousAt_fderiv one_ne_zero).comp_of_eq (cp (r, θ))
      rfl).clm_apply ha.snd'.continuousAt).clm_apply ha.snd'.continuousAt
  have int {F : ℝ × ℝ → ℝ} {r} (hF : ∀ θ, ContinuousAt F (r, θ)) :
      IntervalIntegrable (fun θ => F (r, θ)) volume 0 (2 * π) :=
    (continuous_iff_continuousAt.2 fun θ => (hF θ).comp (by fun_prop)).intervalIntegrable _ _
  have d₁ {r} (hr : r ∈ Icc 0 ρ) (θ) : HasFDerivAt u₁ (u₂ (z + r • e θ)) (z + r • e θ) :=
    ((s₁ hr θ).differentiableAt one_ne_zero).hasFDerivAt
  have radial {r} (hr : r ∈ Icc 0 ρ) :
      ∫ θ in 0..2 * π, u₁ (z + r • e θ) (e θ) + r * u₂ (z + r • e θ) (e θ) (e θ) ≤ 0 := by
    have i := (int (c₁ hr)).sub (int (c₂ (a := fun θ => I * e θ) (by fun_prop) hr))
    refine (intervalIntegral.integral_mono Real.two_pi_pos.le
      ((int (c₁ hr)).add (int (c₂ ce hr))) i fun θ => ?_).trans_eq ?_
    · have := mul_nonpos_of_nonneg_of_nonpos hr.1 (h _ (mem hr θ) (e θ))
      dsimp only
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => -u₁ (z + r • e θ) (I * e θ)) (fun θ _ => ?_) i,
      show e (2 * π) = e 0 from he ▸ (periodic_circleMap 0 1).eq, sub_self]
    have dθ : HasDerivAt (fun θ => z + r • e θ) (r • (I * e θ)) θ :=
      ((de θ).fun_const_smul r).const_add z
    have : HasDerivAt (fun θ => u₁ (z + r • e θ)) (u₂ (z + r • e θ) (r • (I * e θ))) θ :=
      (d₁ hr θ).comp_hasDerivAt_of_eq θ dθ rfl
    refine (this.clm_apply ((de θ).const_mul I)).fun_neg.congr_deriv ?_
    rw [map_smul]
    simp [← mul_assoc, sub_eq_add_neg]
  have flux (r) (hr : r ∈ Ioc 0 ρ) : ∫ θ in 0..2 * π, u₁ (z + r • e θ) (e θ) ≤ 0 := by
    have sub : Icc 0 r ⊆ Icc 0 ρ := Icc_subset_Icc_right hr.2
    have := integral_le_of_hasDerivAt (F := fun r θ => r * u₁ (z + r • e θ) (e θ))
      (F' := fun r θ => u₁ (z + r • e θ) (e θ) + r * u₂ (z + r • e θ) (e θ) (e θ)) hr.1.le
      (fun s hs θ => ((hasDerivAt_id' s).mul
        (((d₁ (sub hs) θ).comp_hasDerivAt_of_eq s (dr s θ) rfl).clm_apply
          (hasDerivAt_const s (e θ)))).congr_deriv (by simp))
      (fun s hs θ => (c₁ (sub hs) θ).add (c₂ ce (sub hs) θ))
      fun s hs => radial (sub (Ioc_subset_Icc_self hs))
    exact nonpos_of_mul_nonpos_right (by simpa using this) hr.1
  have := integral_le_of_hasDerivAt (F := fun r θ => u (z + r • e θ))
    (F' := fun r θ => u₁ (z + r • e θ) (e θ)) hρ (fun r hr θ =>
      ((smooth _ (mem hr θ)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq r
        (dr r θ) rfl)
    (fun r hr => c₁ hr) flux
  rw [← sub_nonpos, ← Real.circleAverage_const (u z) z ρ, ← Real.circleAverage_fun_sub
    (ContinuousOn.circleIntegrable hρ fun w hw =>
      (smooth w (sphere_subset_closedBall hw)).continuousAt.continuousWithinAt)
    (circleIntegrable_const _ _ _)]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa [polar] using this)

end MainClauses.AnabelianReciprocity.ProP.Index.Hodge
