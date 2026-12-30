import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.LogDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.RingHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.InvariantDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.BinomialExponential

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem log_pderiv_W_eq (z : Fin h → ℂ_[p]) (i m : Fin h) :
    pderiv (R := ℂ_[p]) m (logCoordinate p z i) =
      subst (fun _ : Unit => (C (1 + z i)⁻¹ * X i : MvPowerSeries (Fin h) ℂ_[p]))
        (pderiv (R := ℂ_[p]) () (PowerSeries.log ℂ_[p] : MvPowerSeries Unit ℂ_[p])) *
        pderiv (R := ℂ_[p]) m (C (1 + z i)⁻¹ * X i : MvPowerSeries (Fin h) ℂ_[p]) := by
  classical
  have hA0 : constantCoeff (C (1 + z i)⁻¹ * X i : MvPowerSeries (Fin h) ℂ_[p]) = 0 := by
    rw [map_mul, constantCoeff_X, mul_zero]
  have ha : HasSubst (fun _ : Unit => (C (1 + z i)⁻¹ * X i : MvPowerSeries (Fin h) ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun _ => hA0
  have hch := AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain ha (fun _ => hA0) m
    (PowerSeries.log ℂ_[p] : MvPowerSeries Unit ℂ_[p])
  rw [Fintype.sum_unique] at hch
  exact hch

theorem log_C_one_add_add_X_mul_pderiv_W_self (z : Fin h → ℂ_[p]) (hz : ∀ i, 1 + z i ≠ 0) (i : Fin h) :
    (C (1 + z i) + X i) * pderiv (R := ℂ_[p]) i (logCoordinate p z i) = 1 := by
  classical
  set A : MvPowerSeries (Fin h) ℂ_[p] := C (1 + z i)⁻¹ * X i with hA
  have hA0 : constantCoeff A = 0 := by rw [hA, map_mul, constantCoeff_X, mul_zero]
  have ha : HasSubst (fun _ : Unit => A) := hasSubst_of_constantCoeff_zero fun _ => hA0
  have hlog : (1 + X ()) * pderiv (R := ℂ_[p]) () (PowerSeries.log ℂ_[p] : MvPowerSeries Unit ℂ_[p]) =
      1 :=
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.one_add_X_mul_dlog
  have h2 := congrArg (subst (fun _ : Unit => A)) hlog
  have h1 : subst (fun _ : Unit => A) (1 : MvPowerSeries Unit ℂ_[p]) = 1 := by
    rw [← coe_substAlgHom ha, map_one]
  rw [subst_mul ha, subst_add ha, subst_X ha, h1] at h2
  rw [log_pderiv_W_eq, ← hA]
  have hdA : pderiv (R := ℂ_[p]) i A = C (1 + z i)⁻¹ := by
    rw [hA, Derivation.leibniz, pderiv_X_self, pderiv_C, smul_zero, add_zero, smul_eq_mul,
      mul_one]
  rw [hdA]
  have hu : (C (1 + z i) + X i) * C (1 + z i)⁻¹ = 1 + A := by
    rw [hA, add_mul, ← map_mul, mul_inv_cancel₀ (hz i), map_one, mul_comm (X i)]
  rw [show ∀ B : MvPowerSeries (Fin h) ℂ_[p], (C (1 + z i) + X i) * (B * C (1 + z i)⁻¹) =
      ((C (1 + z i) + X i) * C (1 + z i)⁻¹) * B from fun B => by ring, hu]
  exact h2

theorem log_pderiv_W_of_ne (z : Fin h → ℂ_[p]) {i m : Fin h} (hmi : m ≠ i) :
    pderiv (R := ℂ_[p]) m (logCoordinate p z i) = 0 := by
  rw [log_pderiv_W_eq, Derivation.leibniz, pderiv_X_of_ne (Ne.symm hmi), pderiv_C, smul_zero,
    smul_zero, add_zero, mul_zero]

theorem log_C_one_add_add_X_mul_pderiv_W (z : Fin h → ℂ_[p]) (hz : ∀ i, 1 + z i ≠ 0) (m j : Fin h) :
    (C (1 + z m) + X m) * pderiv (R := ℂ_[p]) m (logCoordinate p z j) = if m = j then 1 else 0 := by
  split_ifs with hmj
  · subst hmj
    exact log_C_one_add_add_X_mul_pderiv_W_self z hz _
  · rw [log_pderiv_W_of_ne z hmj, mul_zero]

theorem pderiv_binomialSeries_log_eq (j m : Fin h) (a : ℤ_[p]) :
    pderiv (R := ℤ_[p]) m (onePlusXPadicPow p j a) =
      subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h))
        (pderiv (R := ℤ_[p]) 0 (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)) *
        pderiv (R := ℤ_[p]) m (X j : padicIntMvPowerSeries p h) := by
  have ha : HasSubst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X j
  have hch := AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain ha (fun _ => constantCoeff_X j) m
    (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)
  rw [Fin.sum_univ_one] at hch
  exact hch

theorem one_add_X_mul_pderiv_binomialSeries_log_self (j : Fin h) (a : ℤ_[p]) :
    (1 + X j) * pderiv (R := ℤ_[p]) j (onePlusXPadicPow p j a) = C a * onePlusXPadicPow p j a := by
  have ha : HasSubst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X j
  rw [pderiv_binomialSeries_log_eq, pderiv_X_self, mul_one]
  have hd := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.one_add_X_mul_pderiv_padicBinomialSeries (RingHom.id ℤ_[p]) a
  have h2 := congrArg (subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h))) hd
  have h1 : subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) (1 : MvPowerSeries (Fin 1) ℤ_[p]) = 1 := by
    rw [← coe_substAlgHom ha, map_one]
  rw [subst_mul ha, subst_mul ha, subst_add ha, subst_X ha, subst_C, h1] at h2
  exact h2

theorem pderiv_binomialSeries_log_of_ne {j m : Fin h} (hmj : m ≠ j) (a : ℤ_[p]) :
    pderiv (R := ℤ_[p]) m (onePlusXPadicPow p j a) = 0 := by
  rw [pderiv_binomialSeries_log_eq, pderiv_X_of_ne (Ne.symm hmj), mul_zero]

theorem log_dprod (c : Fin h → ℤ_[p]) (m : Fin h) :
    (1 + X m) * pderiv (R := ℤ_[p]) m (∏ j, onePlusXPadicPow p j (c j)) = C (c m) * ∏ j, onePlusXPadicPow p j (c j) := by
  classical
  have hQ : pderiv (R := ℤ_[p]) m (∏ j ∈ Finset.univ.erase m, onePlusXPadicPow p j (c j)) = 0 := by
    refine Finset.prod_induction _ (fun f => pderiv (R := ℤ_[p]) m f = 0) (fun f g hf hg => ?_) ?_ ?_
    · rw [Derivation.leibniz, hf, hg, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro j hj
      exact pderiv_binomialSeries_log_of_ne (Ne.symm (Finset.ne_of_mem_erase hj)) _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Derivation.leibniz, hQ,
    smul_zero, zero_add, smul_eq_mul]
  rw [show ∀ A B : padicIntMvPowerSeries p h, (1 + X m) * (A * B) = A * ((1 + X m) * B) from
    fun A B => by ring, one_add_X_mul_pderiv_binomialSeries_log_self]
  ring

theorem log_T_one_add_X (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (m : Fin h) :
    taylorShift p z (1 + X m) = C (1 + z m) + X m := by
  rw [(P3_proof h z hz 1 (X m)).2.1, (P3_proof h z hz 1 1).2.2, log_T_X,
    map_add, map_one]
  ring

theorem C_one_add_add_X_mul_pderiv_binomial_prod (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (c : Fin h → ℤ_[p])
    (m : Fin h) :
    (C (1 + z m) + X m) * pderiv (R := ℂ_[p]) m (taylorShift p z (∏ j, onePlusXPadicPow p j (c j))) =
      C ((rankOneBaseCp p).ι (c m)) * taylorShift p z (∏ j, onePlusXPadicPow p j (c j)) := by
  rw [log_T_deriv, ← log_T_one_add_X z hz m, ← (P3_proof h z hz _ _).1,
    log_dprod, (P3_proof h z hz _ _).1, log_T_C]

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
