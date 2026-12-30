import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GenericStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GaloisActionTorsionPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.LinearAlgebra

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
  MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def asOneVarSeries (f : (rankOneBaseCp p).PS) : MvPowerSeries (Fin 1) ℂ_[p] := f

section Rad

theorem torsionPointRadius_pos (n : ℕ) : 0 < torsionPointRadius p n :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem torsionPointRadius_lt_one (n : ℕ) : torsionPointRadius p n < 1 := by
  unfold torsionPointRadius
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply Real.rpow_lt_one_of_one_lt_of_neg hp1
  have hP : 0 < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  exact div_neg_of_neg_of_pos (by norm_num) hP

theorem levelRadius_le_rho (n : ℕ) : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ≤ torsionPointRadius p n := by
  unfold torsionPointRadius AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  have hP : 0 < (p : ℝ) ^ (n + 1) := pow_pos (by linarith) _
  have h := one_div_le_one_div_of_le hP (le_mul_of_one_le_right hP.le (by linarith : (1 : ℝ) ≤ p - 1))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact h

theorem rho_le_levelRadius_succ (n : ℕ) : torsionPointRadius p n ≤ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p (n + 1) := by
  unfold torsionPointRadius AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  have hP : 0 < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := mul_pos (pow_pos (by linarith) _) (by linarith)
  have hq : (p : ℝ) ^ (n + 1 + 1) = (p : ℝ) ^ (n + 1) * p := pow_succ _ _
  have h := one_div_le_one_div_of_le hP
    (show (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ (n + 1 + 1) by
      rw [hq]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos (by linarith : (0 : ℝ) < p) _).le)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact h

theorem mem_tateAlgebraEqualRadius_of_le {r r' : ℝ} (h0 : 0 ≤ r) (h : r ≤ r') {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r') : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  rw [mem_tateAlgebraEqualRadius_iff_tendsto] at hf ⊢
  exact squeeze_zero (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h n) (norm_nonneg _)) hf

end Rad

section S

variable (hp3 : 3 ≤ p)

theorem seriesEvalCp_sF_torsionRootOfUnity_eq_zero (n : ℕ) (χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p])
    (hχ : ∀ t ∈ (rankOneBaseCp p).T, χ t = 1) :
    seriesEvalCp (torsionRootOfUnity p χ n - 1) (multFormalGroupFunctions p hp3).sF = 0 := by
  have hf : (multFormalGroupFunctions p hp3).sF ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
    (multFormalGroupFunctions p hp3).leafCoord_mem _ ((multFormalGroupFunctions p hp3).rho_mem n)
  have h := taylorConstCoeffAtChar_ev hp3 n χ hχ hf
  refine h.symm.trans ?_
  rw [taylorConstCoeffAtChar_eq hp3 n χ hχ, (multFormalGroupFunctions p hp3).levelRestriction_leafCoord n (multFormalGroupData_n0_le hp3 n), AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom_mono]
  simp

theorem one_add_mul_seriesEvalCp_pderiv_sF {r : ℝ} (hr0 : 0 < r) {x : ℂ_[p]} (hx : ‖x‖ ≤ r)
    (hs : asOneVarSeries (multFormalGroupFunctions p hp3).sF ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    (1 + x) * seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (multFormalGroupFunctions p hp3).sF)) = 1 := by
  have h : (1 + X 0) * pderiv (R := ℂ_[p]) 0 (asOneVarSeries (multFormalGroupFunctions p hp3).sF) = 1 :=
    (multFormalGroupFunctions_ds_eq hp3 _).symm.trans (multFormalGroupFunctions p hp3).leafDeriv_leafCoord
  have e := congrArg (seriesEvalCp x) h
  rw [seriesEvalCp_mul hx (add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r)) (hodgeTateJet_pderiv_mem hr0 hs).1,
    seriesEvalCp_add hx (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r), seriesEvalCp_one, seriesEvalCp_X] at e
  exact e

end S

end

end AbsoluteGrothendieck.SenDataFromTilt.J
