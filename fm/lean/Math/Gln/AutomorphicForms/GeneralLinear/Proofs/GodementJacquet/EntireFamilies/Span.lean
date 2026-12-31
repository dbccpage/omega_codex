import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GodementJacquetVectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem entireFamily_eq_sum_of_values (h1 : St_fin1) {Y : Type} (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → Y → ℂ) (hE : ∀ r, Differentiable ℂ (E r)) (σ : ℝ) :
    ∃ (M : ℕ) (x : Fin M → ℂ) (c : Fin M → ℂ → ℂ), (∀ i, σ < (x i).re) ∧ (∀ i, Differentiable ℂ (c i)) ∧
      ∀ s y, ∑ r, E r s * f r y = ∑ i, c i s * ∑ r, E r (x i) * f r y := by
  let X := {s : ℂ // σ < s.re}
  let F : X → Y → ℂ := fun s y => ∑ r, E r s.1 * f r y
  have fd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) := by
    haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range f)) (Submodule.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    have : F s = ∑ r, E r s.1 • f r := by
      funext y; simp [F, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  obtain ⟨M, x, c, hc, hF⟩ := h1 X Y F fd
  have ext : ∀ u ∈ Submodule.span ℂ (Set.range fun (y : Y) (x' : X) => F x' y), ∃ u' : ℂ → ℂ, Differentiable ℂ u' ∧ ∀ s : X, u s = u' s.1 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y, rfl⟩ := hu
      exact ⟨fun s => ∑ r, E r s * f r y, Differentiable.fun_sum fun r _ => (hE r).mul_const _, fun s => rfl⟩
    | zero => exact ⟨fun _ => 0, differentiable_const _, fun s => rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨u', hu', hu2⟩ := hu
      obtain ⟨v', hv', hv2⟩ := hv
      exact ⟨fun s => u' s + v' s, hu'.add hv', fun s => by simp [hu2, hv2]⟩
    | smul a u _ hu =>
      obtain ⟨u', hu', hu2⟩ := hu
      exact ⟨fun s => a * u' s, hu'.const_mul a, fun s => by simp [hu2]⟩
  choose c' hc' hc2 using fun i => ext (c i) (hc i)
  refine ⟨M, fun i => (x i).1, c', fun i => (x i).2, hc', fun s y => ?_⟩
  have hA : Differentiable ℂ fun s => ∑ r, E r s * f r y := Differentiable.fun_sum fun r _ => (hE r).mul_const _
  have hB : Differentiable ℂ fun s => ∑ i, c' i s * ∑ r, E r (x i).1 * f r y := Differentiable.fun_sum fun i _ => (hc' i).mul_const _
  have key : (fun s => ∑ r, E r s * f r y) = fun s => ∑ i, c' i s * ∑ r, E r (x i).1 * f r y := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((σ + 1 : ℝ) : ℂ)) (fun z _ => hA.analyticAt z) (fun z _ => hB.analyticAt z) ?_
    have hop : {s : ℂ | σ < s.re} ∈ 𝓝 ((σ + 1 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hop] with s hs
    have := hF ⟨s, hs⟩ y
    simp only [F] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [hc2 i ⟨s, hs⟩]
  exact congrFun key s

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

theorem bound (hzi : ZetaIntegrandIntegrable) (hL : Lc μ Kp Ts) (R : ℕ) : ∃ σ₀ : ℝ, ∀ Ψ ∈ Ts n, ∀ s : ℂ, σ₀ ≤ s.re - (n + 1) / 2 → ∃ I : ℝ, 0 ≤ I ∧
    ∀ (H : Type) [Group H] (j : GL (Fin n) K →* H) (Φ : H → ℂ) (g : H) (B : ℝ), (∀ x, ‖Φ (g * j x)‖ ≤ B * sz x ^ R) →
      ‖LocalGodementJacquetZeta μ j Ψ Φ s g‖ ≤ B * I := by
  obtain ⟨-, σ₀, hσ⟩ := hzi K μ Kp Ts hL n R
  refine ⟨σ₀, fun Ψ hΨ s hs => ?_⟩
  have hd := hL.dec n Ψ hΨ
  have hint := hσ (s.re - (n + 1) / 2) hs Ψ hd.1.measurable hd.2.1
  refine ⟨∫ x, ‖ex0 (fun y => (sz y : ℂ) ^ R) x * Ψ x * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)‖ ∂muM μ n n,
    integral_nonneg fun _ => norm_nonneg _, fun H _ j Φ g B hB => ?_⟩
  rw [← integral_const_mul]
  unfold LocalGodementJacquetZeta
  refine norm_integral_le_of_norm_le (hint.norm.const_mul B) (Eventually.of_forall fun x => ?_)
  have e1 : ‖exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)‖ = Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖) :=
    ZetaCutoffLimit.norm_ew_eq_exp s x
  have e2 : ‖((Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖) : ℝ) : ℂ)‖ = Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  by_cases h : IsUnit (of x)
  · simp only [ex0, dif_pos h, norm_mul, e1, e2, norm_pow]
    have e3 : ‖(sz h.unit : ℂ)‖ = sz h.unit := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos (ZetaCutoffLimit.one_le_sz _))]
    rw [e3]
    have := hB h.unit
    calc ‖Φ (g * j h.unit)‖ * ‖Ψ x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)
        ≤ (B * sz h.unit ^ R) * ‖Ψ x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖) := by gcongr
      _ = _ := by ring
  · simp [ex0, dif_neg h]
end

end GeneralLinearForms.GodementJacquet.GodementJacquetVectorDecay
