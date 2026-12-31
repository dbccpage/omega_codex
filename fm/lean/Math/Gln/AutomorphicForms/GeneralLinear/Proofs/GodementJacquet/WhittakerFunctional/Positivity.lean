import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.BumpFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n l : ℕ}

theorem T_zero {V : Set (GL (Fin n) ℝ → ℂ)} {T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ} (hI : Inv V (l + 1) T)
    (h0 : (0 : GL (Fin n) ℝ → ℂ) ∈ V) : T 0 = 0 := by
  have := hI.lin 0 h0 0 h0 1
  rw [one_smul, add_zero, one_smul] at this
  have h2 : T 0 + T 0 = T 0 + 0 := by rw [← this, add_zero]
  exact add_left_cancel h2

theorem T_smul {V : Set (GL (Fin n) ℝ → ℂ)} {T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ} (hI : Inv V (l + 1) T)
    (h0 : (0 : GL (Fin n) ℝ → ℂ) ∈ V) (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ V) (a : ℂ) : T (a • f) = a • T f := by
  have := hI.lin f hf 0 h0 a
  rwa [add_zero, T_zero hI h0, add_zero] at this

theorem ex_add (s t : ℝ) : exp (-(2 * Real.pi * I * (s : ℂ))) * exp (-(2 * Real.pi * I * (t : ℂ))) =
    exp (-(2 * Real.pi * I * ((s + t : ℝ) : ℂ))) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem pos_f (hl0 : 0 < l) (hl : l < n) (hm : St_mat) (hr1 : St_r1) (c : ℕ → ℕ × ℂ)
    (hspan : (Submodule.span ℂ (SmoothRealPrincipalSeries n c) : Set _) = SmoothRealPrincipalSeries n c) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (hI : Inv (SmoothRealPrincipalSeries n c) (l + 1) T) (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (hc : HasBoundedCellSupport l f)
    (hT : Continuous (T f))
    (hpos : ∀ z, IsUnipotentTrivialColumns₂ l z → 0 ≤ (exp (-(2 * Real.pi * I * (sup 0 z : ℝ))) * f (wl n * z)).re) :
    0 ≤ (∫ y, exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) * T f (col l y)).re ∧
      (0 < (f (wl n)).re → 0 < (∫ y, exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) * T f (col l y)).re) := by
  have hsm : ∀ (a : ℂ) (g : GL (Fin n) ℝ → ℂ), g ∈ SmoothRealPrincipalSeries n c → a • g ∈ SmoothRealPrincipalSeries n c := by
    intro a g hg; rw [← hspan]; exact Submodule.smul_mem _ a (Submodule.subset_span hg)
  have h0 : (0 : GL (Fin n) ℝ → ℂ) ∈ SmoothRealPrincipalSeries n c := by rw [← hspan]; exact Submodule.zero_mem _
  obtain ⟨v, hv⟩ : ∃ v : (Fin l → ℝ) → ℂ, v = fun y => exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) * T f (col l y) :=
    ⟨_, rfl⟩
  rw [← hv]
  have key : ∀ y : Fin l → ℝ, 0 ≤ (v y).re ∧ (y = 0 → 0 < (f (wl n)).re → 0 < (v y).re) := by
    intro y
    obtain ⟨a, ha⟩ : ∃ a : ℂ, a = exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) := ⟨_, rfl⟩
    have hR := comp_mul_right_mem_smoothRealPrincipalSeries hr1 c f hf (col l y)
    have hg := hsm a _ hR
    have hvy : v y = T (a • fun x => f (x * col l y)) 1 := by
      rw [T_smul hI h0 _ hR, Pi.smul_apply, smul_eq_mul, hv]
      beta_reduce
      rw [← ha, T_at hI f (col l y)]
    have hcl : HasBoundedCellSupport (l + 1) (a • fun x => f (x * col l y)) := by
      obtain ⟨R, hR'⟩ := cl_col hm l f hc y
      refine ⟨R, fun z hz hne => hR' z hz ?_⟩
      intro h; apply hne; simp [h]
    have hpg : ∀ z, IsUnipotentTrivialColumns₂ (l + 1) z → 0 ≤ (exp (-(2 * Real.pi * I * (sup 0 z : ℝ))) *
        (a • fun x => f (x * col l y)) (wl n * z)).re := by
      intro z hz
      have hz' := zs_mul_col hm l z hz y
      have hs : sup 0 (z * col l y) = sup 0 z + lastEntry y := by
        rw [(hm ℝ n).sup 0 z (col l y) hz.1 ((hm ℝ n).col l y 0).1.1, ((hm ℝ n).col l y 0).2.2 0, if_pos ⟨hl0, hl⟩]
      have := hpos _ hz'
      rw [hs, ← ex_add] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [ha, ← mul_assoc, mul_assoc (wl n : GL (Fin n) ℝ) z]; exact this
    have hP := hI.pos _ hg hcl hpg
    refine ⟨hvy ▸ hP.1, fun hy hf0 => ?_⟩
    rw [hvy]
    refine hP.2 ?_
    subst hy
    have e1 : (col l (0 : Fin l → ℝ) : GL (Fin n) ℝ) = 1 := GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_zero l
    have e2 : a = 1 := by rw [ha]; simp [lastEntry]
    simp only [Pi.smul_apply, smul_eq_mul, e1, mul_one, e2, one_mul]; exact hf0
  obtain ⟨R, hR⟩ := supp hm hr1 l hl c T hI f hf hc
  have hvc : Continuous v := by
    rw [hv]
    exact (Continuous.cexp (Continuous.neg (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun a _ => by split_ifs <;> [exact continuous_apply a; exact continuous_const]))))).mul
      (hT.comp (GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col l))
  have hvs : HasCompactSupport v := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin l → ℝ) R) (fun y hy => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hv]; simp only; rw [hR y hy, mul_zero]
  have hvi : Integrable v := hvc.integrable_of_hasCompactSupport hvs
  have hre : (∫ y, v y).re = ∫ y, (v y).re := by
    have := integral_re hvi; simp only [RCLike.re_to_complex] at this; exact this.symm
  rw [hre]
  refine ⟨integral_nonneg fun y => (key y).1, fun hf0 => ?_⟩
  exact (Complex.continuous_re.comp hvc).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hvs.comp_left Complex.zero_re) (fun y => (key y).1) (x := 0) ((key 0).2 rfl hf0).ne'

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
