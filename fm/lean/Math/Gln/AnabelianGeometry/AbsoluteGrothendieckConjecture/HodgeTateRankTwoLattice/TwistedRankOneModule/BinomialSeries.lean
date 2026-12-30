import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.TwistedRankOneModule.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Action.Semilinear
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.PointwiseEstimate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.ExponentDerivative

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def expScaledSeries (μ : ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p] :=
  fun I => μ ^ (I 0) * (((I 0).factorial : ℕ) : ℂ_[p])⁻¹

theorem expScaledSeries_coeff (μ : ℂ_[p]) (n : ℕ) :
    coeff (single 0 n) (expScaledSeries μ) = μ ^ n * ((n.factorial : ℕ) : ℂ_[p])⁻¹ := by
  show μ ^ ((single (0 : Fin 1) n) 0) * (((single (0 : Fin 1) n) 0).factorial : ℂ_[p])⁻¹ = _
  rw [single_eq_same]

theorem expScaledSeries_pderiv (μ : ℂ_[p]) :
    pderiv (R := ℂ_[p]) 0 (expScaledSeries μ) = C μ * expScaledSeries μ := by
  refine finOne_ext_coeff_single fun n => ?_
  rw [coeff_pderiv, coeff_C_mul, single_eq_same, ← single_add, expScaledSeries_coeff, expScaledSeries_coeff,
    Nat.factorial_succ]
  have h1 : ((n.factorial : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  ring

theorem hasSubst_mulFormalLog : HasSubst (fun _ : Fin 1 => (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) :=
  hasSubst_of_constantCoeff_zero fun _ => mulFormalLog_const

def expMulLogSeries (μ : ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p] :=
  subst (fun _ : Fin 1 => (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) (expScaledSeries μ)

theorem expMulLogSeries_coeff (μ : ℂ_[p]) (n : ℕ) :
    coeff (single 0 n) (expMulLogSeries μ) = ∑ j ∈ Finset.range (n + 1),
      μ ^ j * ((j.factorial : ℕ) : ℂ_[p])⁻¹ *
        coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j) := by
  rw [expMulLogSeries, AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.coeff_single_subst_eq_sum_range mulFormalLog_const]
  simp only [expScaledSeries_coeff]

theorem expMulLogSeries_const (μ : ℂ_[p]) : constantCoeff (expMulLogSeries μ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← single_zero (0 : Fin 1), expMulLogSeries_coeff]
  simp

theorem one_add_X_mul_pderiv_expMulLogSeries (μ : ℂ_[p]) :
    (1 + X 0) * pderiv (R := ℂ_[p]) 0 (expMulLogSeries μ) = C μ * expMulLogSeries μ := by
  have hc := AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain (hasSubst_mulFormalLog (p := p)) (fun _ => mulFormalLog_const)
    (0 : Fin 1) (expScaledSeries μ)
  rw [expMulLogSeries, hc, Fin.sum_univ_one, expScaledSeries_pderiv, subst_mul hasSubst_mulFormalLog, subst_C]
  have hl : (1 + X 0) * pderiv (R := ℂ_[p]) 0 (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) = 1 := by
    rw [← mulInvariantDerivation_apply]; exact mulInvariantDerivation_log
  calc (1 + X 0) * (C μ * subst (fun _ : Fin 1 => (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]))
          (expScaledSeries μ) * pderiv (R := ℂ_[p]) 0 (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]))
        = C μ * subst (fun _ : Fin 1 => (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) (expScaledSeries μ) *
          ((1 + X 0) * pderiv (R := ℂ_[p]) 0 (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) := by ring
    _ = _ := by rw [hl, mul_one]

theorem expMulLogSeries_unique (μ : ℂ_[p]) (f : MvPowerSeries (Fin 1) ℂ_[p]) (h0 : constantCoeff f = 1)
    (hf : (1 + X 0) * pderiv (R := ℂ_[p]) 0 f = C μ * f) : f = expMulLogSeries μ :=
  eq_of_one_add_X_mul_pderiv_eq_of_constantCoeff_eq μ f _ (by rw [h0, expMulLogSeries_const]) hf (one_add_X_mul_pderiv_expMulLogSeries μ)

theorem expMulLogSeries_mul (a b : ℂ_[p]) : expMulLogSeries a * expMulLogSeries b = expMulLogSeries (a + b) := by
  refine expMulLogSeries_unique _ _ (by rw [map_mul, expMulLogSeries_const, expMulLogSeries_const, mul_one]) ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show (C (a + b) : MvPowerSeries (Fin 1) ℂ_[p]) = C a + C b from map_add _ _ _]
  have ha := one_add_X_mul_pderiv_expMulLogSeries a
  have hb := one_add_X_mul_pderiv_expMulLogSeries b
  linear_combination (expMulLogSeries a) * hb + (expMulLogSeries b) * ha

theorem expMulLogSeries_zero : expMulLogSeries (0 : ℂ_[p]) = 1 :=
  (expMulLogSeries_unique 0 1 (map_one _) (by rw [pderiv_one, mul_zero, map_zero, zero_mul])).symm

theorem expMulLogSeries_ne (μ : ℂ_[p]) : expMulLogSeries μ ≠ 0 := fun h => by
  have := expMulLogSeries_const μ
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem expMulLogSeries_bin (c : ℤ_[p]) :
    (MvPowerSeries.map (rankOneBaseCp p).ι (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c) : MvPowerSeries (Fin 1) ℂ_[p]) =
      expMulLogSeries ((rankOneBaseCp p).ι c) := by
  have hb : (MvPowerSeries.map (rankOneBaseCp p).ι (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c) :
      MvPowerSeries (Fin 1) ℂ_[p]) = padicBinomialSeries₂ (rankOneBaseCp p).ι c := by
    ext I
    simp [coeff_map, coeff_padicBinomialSeries]
  rw [hb]
  exact expMulLogSeries_unique _ _ (constantCoeff_padicBinomialSeries _ c) (one_add_X_mul_pderiv_padicBinomialSeries _ c)

theorem ds_expMulLogSeries (hp3 : 3 ≤ p) (μ : ℂ_[p]) : (multFormalGroupFunctions p hp3).ds (expMulLogSeries μ) = C μ * expMulLogSeries μ := by
  show mulInvariantDerivation (expMulLogSeries μ) = _
  rw [mulInvariantDerivation_apply]
  exact one_add_X_mul_pderiv_expMulLogSeries μ

theorem constantCoeff_formalActionOnSeries (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    constantCoeff (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ f) = σ • constantCoeff f := by
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries_apply, ← coeff_zero_eq_constantCoeff_apply, ← single_zero (0 : Fin 1),
    AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.coeff_single_subst_eq_sum_range (by
      rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_padicBinomialSeries]; simp)]
  simp [coeff_map]
  rfl

theorem expMulLogSeries_actAll (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) (μ : ℂ_[p]) :
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ (expMulLogSeries μ) =
      expMulLogSeries ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • μ) := by
  set P := AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p
  refine expMulLogSeries_unique _ _ ?_ ?_
  · rw [constantCoeff_formalActionOnSeries, expMulLogSeries_const]
    exact smul_one (σ : padicAbsGaloisGroup p)
  · have h := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.ds_act_eq_chi_mul (hp3 := hp3) σ (expMulLogSeries μ)
    change mulInvariantDerivation (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries P σ (expMulLogSeries μ)) =
      (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) : MvPowerSeries (Fin 1) ℂ_[p]) *
        AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries P σ (mulInvariantDerivation (expMulLogSeries μ)) at h
    rw [mulInvariantDerivation_apply, mulInvariantDerivation_apply, one_add_X_mul_pderiv_expMulLogSeries, map_mul, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries_C] at h
    set A : MvPowerSeries (Fin 1) ℂ_[p] := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries P σ (expMulLogSeries μ) with hA
    have h' : (1 + X 0) * pderiv (R := ℂ_[p]) 0 A =
        (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) : MvPowerSeries (Fin 1) ℂ_[p]) * (C (σ • μ) * A) := h
    rw [h', map_mul, mul_assoc]

theorem expMulLogSeries_act (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) (μ : ℂ_[p]) :
    (multFormalGroupFunctions p hp3).act σ (expMulLogSeries μ) = expMulLogSeries ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • μ) :=
  expMulLogSeries_actAll hp3 σ μ

end

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx
