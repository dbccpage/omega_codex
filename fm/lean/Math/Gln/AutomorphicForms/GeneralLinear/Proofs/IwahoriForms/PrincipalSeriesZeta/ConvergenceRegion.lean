import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.SupportInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem sr_pos {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (hχ : Chr χ ρ) (hχc : Continuous χ) {ν : Measure (GL (Fin n) (v.adicCompletion k))} (hν : IsHaarProbabilityOn (KO v n) ν) {R : ℝ} (R0 : 0 ≤ R) :
    (∫ κ, (SR χ R n).indicator (fun _ => (1 : ℂ)) κ ∂ν) ≠ 0 := by
  have := hν.prob
  have cE : ∀ a b : Fin n, Continuous fun g : GL (Fin n) (v.adicCompletion k) => g.val a b := fun a b => by
    have h0 : Continuous fun g : GL (Fin n) (v.adicCompletion k) => (g.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_val
    exact (continuous_apply b).comp ((continuous_apply a).comp h0)
  have hc : IsClosed (SR χ R n) := by
    have : SR χ R n = ⋂ (p : Tri n) (_ : p.1.1 ≠ p.1.2) (x : v.adicCompletion k) (_ : ‖x‖ ≤ R), {κ | χ (x * κ.val p.1.2 p.1.1) = 1} := by
      ext κ; simp [SR]
    rw [this]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hχc.comp (continuous_const.mul (cE _ _))) continuous_const
  rw [integral_indicator_const _ hc.measurableSet]
  have rp : 0 < ρ / (R + 1) := div_pos hχ.pos (by linarith)
  have hU : IsOpen {κ : GL (Fin n) (v.adicCompletion k) | ∀ a b : Fin n, b < a → ‖κ.val a b‖ < ρ / (R + 1)} := by
    have : {κ : GL (Fin n) (v.adicCompletion k) | ∀ a b : Fin n, b < a → ‖κ.val a b‖ < ρ / (R + 1)} = ⋂ (a : Fin n) (b : Fin n) (_ : b < a), {κ | ‖κ.val a b‖ < ρ / (R + 1)} := by
      ext κ; simp
    rw [this]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => isOpen_lt (cE a b).norm continuous_const
  have h1 := hν.pos _ hU ⟨1, (KO v n).one_mem, fun a b hab => by simp [hab.ne', rp]⟩
  have hsub : {κ : GL (Fin n) (v.adicCompletion k) | ∀ a b : Fin n, b < a → ‖κ.val a b‖ < ρ / (R + 1)} ⊆ SR χ R n := by
    intro κ hκ p hp x hx
    refine hχ.one _ ?_
    have := hκ p.1.2 p.1.1 (lt_of_le_of_ne p.2 hp)
    rw [norm_mul]
    calc ‖x‖ * ‖κ.val p.1.2 p.1.1‖ ≤ R * (ρ / (R + 1)) := mul_le_mul hx this.le (norm_nonneg _) R0
      _ = ρ * (R / (R + 1)) := by ring
      _ ≤ ρ := mul_le_of_le_one_right hχ.pos.le ((div_le_one (by linarith)).2 (by linarith))
  have h2 : 0 < ν (SR χ R n) := h1.trans_le (measure_mono hsub)
  have h3 : ν.real (SR χ R n) ≠ 0 := (ENNReal.toReal_pos h2.ne' (measure_ne_top _ _)).ne'
  simpa using h3

theorem exists_norm_mul_qs_lt_one (hq : 1 < q v) (α : List ℂ) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ i : ℕ, ‖α.getD i 1 * qs v s‖ < 1 := by
  have q0 : 0 < q v := by linarith
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ i : ℕ, ‖α.getD i 1‖ ≤ B := by
    refine ⟨1 + (α.map fun z => ‖z‖).sum, ?_, fun i => ?_⟩
    · have : 0 ≤ (α.map fun z => ‖z‖).sum := List.sum_nonneg (by simp)
      linarith
    · have h0 : 0 ≤ (α.map fun z => ‖z‖).sum := List.sum_nonneg (by simp)
      by_cases h : i < α.length
      · rw [List.getD_eq_getElem _ _ h]
        have := List.single_le_sum (l := α.map fun z => ‖z‖) (by simp) ‖α[i]‖ (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
        linarith
      · rw [List.getD_eq_default _ _ (not_lt.1 h)]; simp [h0]
  refine ⟨Real.log B / Real.log (q v), fun s hs i => ?_⟩
  have lq : 0 < Real.log (q v) := Real.log_pos hq
  have B0 : 0 < B := by linarith
  rw [norm_mul, qs, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re, Real.rpow_neg q0.le]
  have h1 : B < q v ^ s.re := by
    rw [Real.rpow_def_of_pos q0]
    calc B = Real.exp (Real.log B) := (Real.exp_log B0).symm
      _ < _ := Real.exp_lt_exp.2 (by have := (div_lt_iff₀ lq).1 hs; linarith)
  rw [← div_eq_mul_inv, div_lt_one (B0.trans h1)]
  exact (hB i).trans_lt h1

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
