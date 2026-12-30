import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

theorem schwarz (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (h0 : φ 0 = 0) (R K : ℝ) (hK : ∀ σ, ‖σ‖ ≤ R → ‖φ σ‖ ≤ K) (s : ℂ) (hs : ‖s‖ < R) :
    ‖dslope φ 0 s‖ ≤ K / R := by
  refine Complex.norm_dslope_le_div_of_mapsTo_ball hφ.differentiableOn ?_ (by simpa using hs)
  intro σ hσ
  rw [h0]
  simp only [Metric.mem_ball, dist_zero_right, Metric.mem_closedBall] at hσ ⊢
  exact hK σ hσ.le

theorem dslope_sub_sub_sum_mul {ι : Type} [Fintype ι] (a b : ℂ → ℂ) (c : ι → ℂ) (ψ : ι → ℂ → ℂ) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hψ : ∀ i, Differentiable ℂ (ψ i)) (s : ℂ) :
    dslope (fun σ => a σ - b σ - ∑ i, c i * ψ i σ) 0 s = dslope a 0 s - dslope b 0 s - ∑ i, c i * dslope (ψ i) 0 s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [dslope_same]
    exact (((ha 0).hasDerivAt.sub (hb 0).hasDerivAt).sub (HasDerivAt.fun_sum fun i _ => ((hψ i) 0).hasDerivAt.const_mul (c i))).deriv
  · simp only [dslope_of_ne _ hs, slope_def_field, sub_zero]
    have : ∑ i, c i * ((ψ i s - ψ i 0) / s) = (∑ i, c i * ψ i s - ∑ i, c i * ψ i 0) / s := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]; ring

theorem differentiable_dslope_zero (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) : Differentiable ℂ (dslope φ 0) := by
  have := (Complex.differentiableOn_dslope (f := φ) (c := 0) (s := Set.univ) Filter.univ_mem).2 hφ.differentiableOn
  exact differentiableOn_univ.1 this

theorem dslope_zero_fun (s : ℂ) : dslope (fun _ : ℂ => (0 : ℂ)) 0 s = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [dslope_same]
  · simp [dslope_of_ne _ hs, slope_def_field]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem lie_smul (X : Matrix (Fin n) (Fin n) 𝕜) (c : ℂ) (f : GL (Fin n) 𝕜 → ℂ) : li X (c • f) = c • li X f := by
  funext g
  simp only [lie, Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field]

theorem lie_zero' (f : GL (Fin n) 𝕜 → ℂ) : li (0 : Matrix (Fin n) (Fin n) 𝕜) f = 0 := by
  funext g
  have h : ∀ t : ℝ, (Matrix.isUnit_exp ((t : 𝕜) • (0 : Matrix (Fin n) (Fin n) 𝕜))).unit = 1 := by
    intro t; apply Units.ext; simp
  show deriv (fun t : ℝ => f (g * (Matrix.isUnit_exp ((t : 𝕜) • (0 : Matrix (Fin n) (Fin n) 𝕜))).unit)) 0 = 0
  simp only [h]
  rw [deriv_const]

theorem wordDeriv_smul (w : List (Fin n × Fin n × Bool)) (c : ℂ) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative w (c • f) = c • wordDerivative w f := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show fld p (wordDerivative w (c • f)) = c • fld p (wordDerivative w f)
    rw [ih]; exact lie_smul _ _ _

theorem wordDeriv_zero (w : List (Fin n × Fin n × Bool)) : wordDerivative w (0 : GL (Fin n) 𝕜 → ℂ) = 0 := by
  have := wordDeriv_smul w 0 (0 : GL (Fin n) 𝕜 → ℂ)
  simpa using this

theorem wordDeriv_append (w' w : List (Fin n × Fin n × Bool)) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative (w' ++ w) f = wordDerivative w' (wordDerivative w f) := by
  unfold wordDerivative; rw [List.foldr_append]

theorem li_sum_smul (k1b : LieDerivativeRules) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) {ι : Type} (S : Finset ι) (r : ι → ℝ) (X : ι → Matrix (Fin n) (Fin n) 𝕜) :
    li (∑ i ∈ S, r i • X i) f = ∑ i ∈ S, (r i : ℂ) • li (X i) f := by
  induction S using Finset.induction_on with
  | empty => simp [lie_zero']
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, (k1b 𝕜 n f f hf hf (X i)).1, ih]

theorem mat_dec (Y : Matrix (Fin n) (Fin n) 𝕜) : Y = ∑ p : Fin n × Fin n × Bool,
    (if p.2.2 then (RCLike.im (Y p.1 p.2.1) : ℝ) else RCLike.re (Y p.1 p.2.1)) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) := by
  conv_lhs => rw [matrix_eq_sum_single Y]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, smul_single, ← single_add]
  congr 1
  simp only [RCLike.real_smul_eq_coe_mul, mul_one]
  rw [add_comm]; exact (RCLike.re_add_im _).symm

theorem lieDeriv_eq_sum_basisField (k1b : LieDerivativeRules) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (Y : Matrix (Fin n) (Fin n) 𝕜) (x : GL (Fin n) 𝕜) :
    li Y f x = ∑ p : Fin n × Fin n × Bool, ((if p.2.2 then (RCLike.im (Y p.1 p.2.1) : ℝ) else RCLike.re (Y p.1 p.2.1) : ℝ) : ℂ) * fld p f x := by
  conv_lhs => rw [mat_dec Y, li_sum_smul k1b hf]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem continuous_of_smooth_generalLinearGroup {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : Continuous f := by
  obtain ⟨Φ, hΦ, hfΦ⟩ := hf 1
  have e : f = fun h => Φ (h.val : Fin n → Fin n → 𝕜) := by
    funext h; simpa using hfΦ h
  rw [e]
  have hc : Continuous (fun h : GL (Fin n) 𝕜 => (h.val : Matrix (Fin n) (Fin n) 𝕜)) := Units.continuous_val
  refine hΦ.continuousOn.comp_continuous hc fun h => ?_
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero

end GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference
