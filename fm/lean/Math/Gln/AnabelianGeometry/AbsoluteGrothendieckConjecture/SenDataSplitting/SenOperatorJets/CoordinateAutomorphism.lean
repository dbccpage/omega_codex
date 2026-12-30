import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.VanishingOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.LogExp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.BinomialExponential

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem log_coordinate_eq_subst_log (i : Fin h) :
    logOneAddX₂ p i = PowerSeries.subst (X i : padicComplexPowerSeries p h) (PowerSeries.log ℂ_[p]) := by
  classical
  ext J
  rw [PowerSeries.coeff_subst_single, PowerSeries.coeff_log]
  change (if J = Finsupp.single i (J i) ∧ 0 < J i then (-1 : ℂ_[p]) ^ (J i + 1) / (J i : ℂ_[p]) else 0) = _
  by_cases hJ : J = Finsupp.single i (J i)
  · by_cases h0 : J i = 0
    · rw [if_neg (by omega), if_pos hJ, if_pos h0]
    · rw [if_pos ⟨hJ, Nat.pos_of_ne_zero h0⟩, if_pos hJ, if_neg h0]
      simp [map_div₀]
  · rw [if_neg (fun h' => hJ h'.1), if_neg hJ]

theorem subst_log_exp_sub_one₂ : PowerSeries.subst (PowerSeries.log ℂ_[p]) (PowerSeries.exp ℂ_[p] - 1) =
    (PowerSeries.X : PowerSeries ℂ_[p]) := by
  have h1 : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.expMulLogPowerSeries (1 : ℂ_[p]) = 1 + PowerSeries.X := by
    refine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.eq_of_one_add_X_mul_derivative_eq_C_mul 1 (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.one_add_X_mul_derivative_expMulLogPowerSeries 1) ?_ ?_
    · rw [map_add, Derivation.map_one_eq_zero, PowerSeries.derivative_X, zero_add, mul_one, map_one, one_mul]
    · rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.expMulLogPowerSeries_const, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  unfold AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.expMulLogPowerSeries at h1
  rw [PowerSeries.rescale_one, RingHom.id_apply] at h1
  rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, h1, ← map_one (PowerSeries.C (R := ℂ_[p])),
    PowerSeries.subst_C]
  simp

theorem subst_exp_sub_one_log : PowerSeries.subst (PowerSeries.exp ℂ_[p] - 1) (PowerSeries.log ℂ_[p]) =
    (PowerSeries.X : PowerSeries ℂ_[p]) := by
  have := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps.log_subst_rescale_exp_sub_one (Cp := ℂ_[p]) 1
  rw [PowerSeries.rescale_one, RingHom.id_apply, map_one, one_mul] at this
  exact this

theorem subst_psub {a : Fin h → padicComplexPowerSeries p h} (ha : HasSubst a) {b : padicComplexPowerSeries p h}
    (hb : PowerSeries.HasSubst b) (f : PowerSeries ℂ_[p]) :
    subst a (PowerSeries.subst b f) = PowerSeries.subst (subst a b) f := by
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply hb.const ha]

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def coordinateLinearForm (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (i : Fin (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ k, C (linearFormMatrix c up i k) * X k

def inverseExpCoordinates (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (i : Fin (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  PowerSeries.subst (coordinateLinearForm c up i) (PowerSeries.exp ℂ_[p] - 1)

theorem constantCoeff_coordinateLinearForm (i : Fin (d + 1 + e)) : constantCoeff (coordinateLinearForm c up i) = 0 := by
  unfold coordinateLinearForm
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_mul, constantCoeff_X, mul_zero]

theorem coordinateAut_hasSubst_L (i : Fin (d + 1 + e)) : PowerSeries.HasSubst (coordinateLinearForm c up i) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_coordinateLinearForm i)

theorem constantCoeff_inverseExpCoordinates (i : Fin (d + 1 + e)) : constantCoeff (inverseExpCoordinates c up i) = 0 := by
  unfold inverseExpCoordinates
  rw [PowerSeries.subst_def]
  exact constantCoeff_subst_eq_zero (PowerSeries.HasSubst.const (coordinateAut_hasSubst_L i)) (fun _ => constantCoeff_coordinateLinearForm i)
    (by rw [map_sub, map_one]; exact sub_eq_zero.mpr PowerSeries.constantCoeff_exp)

theorem coordinateAut_hasSubst_psi : HasSubst (inverseExpCoordinates (p := p) c up) :=
  hasSubst_of_constantCoeff_zero fun i => constantCoeff_inverseExpCoordinates i

theorem constantCoeff_append_coordinates (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (k : Fin (d + 1 + e)) :
    constantCoeff (Fin.append th u k) = 0 := by
  rw [append_eq_logCoordinate_of_logarithmIdentity hHT hL, invMatrixLogCoordinate, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : constantCoeff (logOneAddX₂ p i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change logOneAddX₂ p i 0 = 0
    simp [logOneAddX₂]
  rw [map_mul, h0, mul_zero]

theorem hasSubst_append_of_logId (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) : HasSubst (Fin.append th u) :=
  hasSubst_of_constantCoeff_zero fun k => constantCoeff_append_coordinates hHT hL k

theorem psi_log (i : Fin (d + 1 + e)) :
    subst (inverseExpCoordinates (p := p) c up) (logOneAddX₂ p i) = coordinateLinearForm c up i := by
  rw [log_coordinate_eq_subst_log, subst_psub coordinateAut_hasSubst_psi (PowerSeries.HasSubst.X i), subst_X coordinateAut_hasSubst_psi, inverseExpCoordinates,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one (coordinateAut_hasSubst_L i), subst_exp_sub_one_log,
    PowerSeries.subst_X (coordinateAut_hasSubst_L i)]

theorem psi_Y (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (k : Fin (d + 1 + e)) :
    subst (inverseExpCoordinates (p := p) c up) (Fin.append th u k) = X k := by
  rw [append_eq_logCoordinate_of_logarithmIdentity hHT hL, invMatrixLogCoordinate]
  rw [← coe_substAlgHom coordinateAut_hasSubst_psi, map_sum]
  simp_rw [map_mul, coe_substAlgHom, subst_C, psi_log, coordinateLinearForm]
  rw [sum_C_mul_sum_C_mul, linearFormMatrixInv_mul_linearFormMatrix hHT, sum_C_one_mul]

theorem Y_psi (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (i : Fin (d + 1 + e)) :
    subst (Fin.append th u) (inverseExpCoordinates (p := p) c up i) = X i := by
  have hY := hasSubst_append_of_logId hHT hL
  have hLi : subst (Fin.append th u) (coordinateLinearForm (p := p) c up i) = logOneAddX₂ p i := by
    rw [(logIdentity_iff_linearFormMatrix th u).1 hL i, coordinateLinearForm, ← coe_substAlgHom hY, map_sum]
    simp_rw [map_mul, coe_substAlgHom, subst_C, subst_X hY]
  rw [inverseExpCoordinates, subst_psub hY (coordinateAut_hasSubst_L i), hLi, log_coordinate_eq_subst_log,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log (PowerSeries.HasSubst.X i), subst_log_exp_sub_one₂,
    PowerSeries.subst_X (PowerSeries.HasSubst.X i)]

theorem subst_inverseExpCoordinates_subst_append (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (g : padicComplexPowerSeries p (d + 1 + e)) :
    subst (inverseExpCoordinates (p := p) c up) (subst (Fin.append th u) g) = g := by
  rw [subst_comp_subst_apply (hasSubst_append_of_logId hHT hL) coordinateAut_hasSubst_psi]
  simp_rw [psi_Y hHT hL]
  rw [subst_self]
  rfl

theorem subst_append_subst_inverseExpCoordinates (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (f : padicComplexPowerSeries p (d + 1 + e)) :
    subst (Fin.append th u) (subst (inverseExpCoordinates (p := p) c up) f) = f := by
  rw [subst_comp_subst_apply coordinateAut_hasSubst_psi (hasSubst_append_of_logId hHT hL)]
  simp_rw [Y_psi hHT hL]
  rw [subst_self]
  rfl

end
end AbsoluteGrothendieck.W71.Sn
