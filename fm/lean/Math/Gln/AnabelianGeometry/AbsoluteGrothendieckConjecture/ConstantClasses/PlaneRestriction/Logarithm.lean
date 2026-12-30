import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.SubstitutionDerivatives

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [IsAlgClosed K]

def opJ (io : ℂ_[p] →+* K) (bb cc : Fin h → K) : padicComplexPowerSeries p h →+* MvPowerSeries (Fin 2) K :=
  (substAlgHom (R := K) (op_S_hs bb cc)).toRingHom.comp (MvPowerSeries.map io)

variable (io : ℂ_[p] →+* K) (bb cc : Fin h → K)

theorem op_J_apply (f : padicComplexPowerSeries p h) : opJ io bb cc f = subst (opS bb cc) (MvPowerSeries.map io f) :=
  substAlgHom_apply (op_S_hs bb cc) _

theorem op_J_C (a : ℂ_[p]) : opJ io bb cc (C a) = C (io a) := by
  rw [op_J_apply, map_C, subst_C]

theorem op_J_X (i : Fin h) : opJ io bb cc (X i) = exM (bb i) (cc i) - 1 := by
  rw [op_J_apply, map_X, subst_X (op_S_hs bb cc)]
  rfl

theorem op_S_const (i : Fin h) : constantCoeff (opS bb cc i) = 0 := by
  rw [opS, map_sub, constantCoeff_linearExp, map_one, sub_self]

theorem op_J_const (f : padicComplexPowerSeries p h) : constantCoeff (opJ io bb cc f) = io (constantCoeff f) := by
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (opJ io bb cc (f - C (constantCoeff f))) = 0 := by
    rw [op_J_apply]
    refine constantCoeff_subst_eq_zero (op_S_hs bb cc) (op_S_const bb cc) ?_
    rw [constantCoeff_map, map_sub, constantCoeff_C, sub_self, map_zero]
  conv_lhs => rw [hf]
  rw [map_add, map_add, h0, add_zero, op_J_C, constantCoeff_C]

theorem op_J_d0 (f : padicComplexPowerSeries p h) : pderiv (R := K) 0 (opJ io bb cc f) =
    ∑ i, opJ io bb cc (pderiv (R := ℂ_[p]) i f) * (C (bb i) * exM (bb i) (cc i)) := by
  rw [op_J_apply, pderiv_subst_chain_rule₂ (op_S_hs bb cc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mvPowerSeries_map, op_J_apply, opS, map_sub, pderiv_one, sub_zero, pderiv_zero_linearExp]

theorem op_J_d1 (f : padicComplexPowerSeries p h) : pderiv (R := K) 1 (opJ io bb cc f) =
    ∑ i, opJ io bb cc (pderiv (R := ℂ_[p]) i f) * (C (cc i) * exM (bb i) (cc i)) := by
  rw [op_J_apply, pderiv_subst_chain_rule₂ (op_S_hs bb cc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mvPowerSeries_map, op_J_apply, opS, map_sub, pderiv_one, sub_zero, pderiv_one_linearExp]

theorem op_J_log (i : Fin h) : opJ io bb cc (logOneAddX₂ p i) = opL (bb i) (cc i) := by
  have h1 : opJ io bb cc (pderiv (R := ℂ_[p]) i (logOneAddX₂ p i)) * exM (bb i) (cc i) = 1 := by
    have := congrArg (opJ io bb cc) (one_add_X_mul_pderiv_log_self (p := p) i)
    rw [map_mul, map_add, map_one, op_J_X] at this
    rw [← this]; ring
  have h2 : ∀ a : Fin h → K, ∑ m, opJ io bb cc (pderiv (R := ℂ_[p]) m (logOneAddX₂ p i)) * (C (a m) * exM (bb m) (cc m)) =
      C (a i) := by
    intro a
    rw [Finset.sum_eq_single i (fun m _ hm => by
      rw [pderiv_log_one_add_X_of_ne i m hm, map_zero, zero_mul]) (by simp)]
    linear_combination (C (a i) : MvPowerSeries (Fin 2) K) * h1
  apply pderiv.ext
  · rw [Fin.forall_fin_two]
    constructor
    · rw [op_J_d0, h2]
      simp [opL, Derivation.leibniz, pderiv_X_of_ne]
    · rw [op_J_d1, h2]
      simp [opL, Derivation.leibniz, pderiv_X_of_ne]
  · rw [op_J_const, op_L_const, ← coeff_zero_eq_constantCoeff_apply]
    change io (logOneAddX₂ p i 0) = 0
    simp [logOneAddX₂]

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
