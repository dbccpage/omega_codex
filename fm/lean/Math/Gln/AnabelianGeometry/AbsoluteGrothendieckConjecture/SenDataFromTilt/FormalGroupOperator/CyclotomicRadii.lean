import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem p_gt_one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem pow_succ_mul_sub_one_pos (n : ℕ) : 0 < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := by
  have h1 := p_gt_one p
  have : (0 : ℝ) < p := by linarith
  exact mul_pos (pow_pos this _) (by linarith)

theorem rho_lt_one (n : ℕ) : torsionPointRadius p n < 1 := by
  unfold torsionPointRadius
  apply Real.rpow_lt_one_of_one_lt_of_neg (p_gt_one p)
  exact div_neg_of_neg_of_pos (by norm_num) (pow_succ_mul_sub_one_pos p n)

theorem cyclotomicRadius_mono (n m : ℕ) (h : n ≤ m) : torsionPointRadius p n ≤ torsionPointRadius p m := by
  unfold torsionPointRadius
  apply Real.rpow_le_rpow_of_exponent_le (p_gt_one p).le
  have h1 := p_gt_one p
  have hn := pow_succ_mul_sub_one_pos p n
  have hpm : (p : ℝ) ^ (n + 1) ≤ (p : ℝ) ^ (m + 1) :=
    pow_le_pow_right₀ h1.le (by omega)
  rw [div_le_div_iff₀ hn (pow_succ_mul_sub_one_pos p m)]
  have : (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ (m + 1) * ((p : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hpm (by linarith)
  linarith

theorem rho_ge_half (hp3 : 3 ≤ p) (n : ℕ) :
    (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ torsionPointRadius p n := by
  unfold torsionPointRadius
  apply Real.rpow_le_rpow_of_exponent_le (p_gt_one p).le
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hn := pow_succ_mul_sub_one_pos p n
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := by nlinarith
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hn (by norm_num)]
  linarith

theorem r_le_rho (hp3 : 3 ≤ p) (n : ℕ) : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ≤ torsionPointRadius p n := by
  unfold torsionPointRadius AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius
  apply Real.rpow_le_rpow_of_exponent_le (p_gt_one p).le
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h0 : (0 : ℝ) < (p : ℝ) ^ (n + 1) := pow_pos (by linarith) _
  push_cast
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (pow_succ_mul_sub_one_pos p n) h0]
  nlinarith

theorem tendsto_cyclotomicRadius_one : Tendsto (fun n => torsionPointRadius p n) atTop (𝓝 1) := by
  have h1 := p_gt_one p
  have hp0 : (0 : ℝ) < p := by linarith
  have he : Tendsto (fun n : ℕ => -(1 : ℝ) / ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1)) atTop atTop := by
      apply Tendsto.atTop_mul_const (by linarith)
      exact (tendsto_pow_atTop_atTop_of_one_lt h1).comp (tendsto_add_atTop_nat 1)
    have := (tendsto_inv_atTop_zero.comp hq).neg
    simp only [neg_zero] at this
    refine this.congr fun n => ?_
    simp [Function.comp, neg_div, div_eq_mul_inv]
  have hc : Tendsto (fun x : ℝ => (p : ℝ) ^ x) (𝓝 0) (𝓝 ((p : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hp0.ne').tendsto
  rw [Real.rpow_zero] at hc
  exact hc.comp he

variable {p}

theorem norm_sharpRadiusElement_eps_eq_rho {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (n : ℕ) : ‖sharpRadiusElement p TD (TD.eps 0 - 1) n‖ = torsionPointRadius p n := by
  have h1 := p_gt_one p
  have hp0 : (0 : ℝ) < p := by linarith
  unfold sharpRadiusElement
  rw [TD.sharp_norm]
  set y := (iterateFrobeniusEquiv Cb p (n + 2)).symm (TD.eps 0 - 1) with hy
  have hyp : y ^ (p ^ (n + 2)) = TD.eps 0 - 1 := by
    have := (iterateFrobeniusEquiv Cb p (n + 2)).apply_symm_apply (TD.eps 0 - 1)
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    exact this
  have hN : p ^ (n + 2) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hnorm : ‖y‖ ^ (p ^ (n + 2)) = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
    rw [← norm_pow, hyp, TD.norm_eps_sub_one]
  have : ‖y‖ = ((p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1)))) ^ (((p ^ (n + 2) : ℕ) : ℝ)⁻¹) := by
    rw [← hnorm, Real.pow_rpow_inv_natCast (norm_nonneg _) hN]
  rw [this, ← Real.rpow_mul hp0.le]
  unfold torsionPointRadius
  congr 1
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpn : (p : ℝ) ≠ 0 := hp0.ne'
  push_cast
  field_simp
  ring

theorem tiltRadiiCofinal_holds : tiltRadiiCofinal := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD
  have h1 := p_gt_one p
  have hvp := TD.norm_eps_sub_one
  refine ⟨?_, ?_, fun n => norm_sharpRadiusElement_eps_eq_rho TD n, r_le_rho p hp3, ?_, cyclotomicRadius_mono p, ?_⟩
  · rw [hvp]; exact Real.rpow_pos_of_pos (by linarith) _
  · rw [hvp]
    apply Real.rpow_lt_one_of_one_lt_of_neg h1
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) this
    linarith
  · intro n
    exact ⟨rho_ge_half p hp3 n, rho_lt_one p n,
      sharpRadiusElement p TD (TD.eps 0 - 1) n, norm_sharpRadiusElement_eps_eq_rho TD n⟩
  · intro r hr
    exact ((tendsto_cyclotomicRadius_one p).eventually (lt_mem_nhds hr.2.1)).exists.imp fun _ h => h.le

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
