import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.ModuleFunctionPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def formalSeriesExp (a : padicComplexPowerSeries p h) : padicComplexPowerSeries p h := PowerSeries.subst a (PowerSeries.exp ℂ_[p])

theorem e1_pderiv : pderiv (R := ℂ_[p]) (0 : Fin 1)
    (PowerSeries.subst (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) (PowerSeries.exp ℂ_[p])) =
    PowerSeries.subst (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) (PowerSeries.exp ℂ_[p]) := by
  ext n
  rw [coeff_pderiv, PowerSeries.coeff_subst_single, PowerSeries.coeff_subst_single,
    if_pos (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.finsupp_fin_one_eq_single_zero _), if_pos (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps.finsupp_fin_one_eq_single_zero _)]
  have h1 := congrArg (PowerSeries.coeff (n 0)) (PowerSeries.derivative_exp ℂ_[p])
  rw [PowerSeries.coeff_derivative] at h1
  rw [← h1]
  simp

theorem pderiv_formalSeriesExp {a : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) (i : Fin h) :
    pderiv (R := ℂ_[p]) i (formalSeriesExp a) = formalSeriesExp a * pderiv (R := ℂ_[p]) i a := by
  have hs : HasSubst (fun _ : Fin 1 => a) := hasSubst_of_constantCoeff_zero fun _ => ha
  have e : subst (fun _ : Fin 1 => a)
      (PowerSeries.subst (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) (PowerSeries.exp ℂ_[p])) = formalSeriesExp a := by
    rw [PowerSeries.subst_def, subst_comp_subst_apply (PowerSeries.HasSubst.X (0 : Fin 1)).const hs]
    simp only [subst_X hs]
    rfl
  rw [← e, pderiv_subst_chain_rule₂ hs, Fin.sum_univ_one, e1_pderiv]

theorem exists_formalSeriesExp_eq_one_add_mul {a : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) : ∃ G, formalSeriesExp a = 1 + a * G := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  obtain ⟨G, hG⟩ : (PowerSeries.X : PowerSeries ℂ_[p]) ∣ PowerSeries.exp ℂ_[p] - 1 :=
    PowerSeries.X_dvd_iff.2 (by simp)
  refine ⟨PowerSeries.subst a G, ?_⟩
  have e : PowerSeries.exp ℂ_[p] = 1 + PowerSeries.X * G := by rw [← hG]; ring
  rw [formalSeriesExp, e, ← PowerSeries.coe_substAlgHom hs, map_add, map_one, map_mul, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hs]

theorem senJet_ex_const {a : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) : constantCoeff (formalSeriesExp a) = 1 := by
  obtain ⟨G, hG⟩ := exists_formalSeriesExp_eq_one_add_mul ha
  rw [hG, map_add, map_one, map_mul, ha, zero_mul, add_zero]

theorem eq_one_of_pderiv_eq_zero {F : padicComplexPowerSeries p h} (h0 : constantCoeff F = 1) (hd : ∀ i, pderiv (R := ℂ_[p]) i F = 0) : F = 1 := by
  rw [← sub_eq_zero]
  refine AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.eq_zero_of_pderiv (by rw [map_sub, h0, map_one, sub_self]) fun i => ?_
  rw [map_sub, hd i, Derivation.map_one_eq_zero, sub_zero]

theorem formalSeriesExp_mul_formalSeriesExp_neg {a : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) : formalSeriesExp a * formalSeriesExp (-a) = 1 := by
  have hn : constantCoeff (-a) = 0 := by rw [map_neg, ha, neg_zero]
  refine eq_one_of_pderiv_eq_zero (by rw [map_mul, senJet_ex_const ha, senJet_ex_const hn, mul_one]) fun i => ?_
  rw [Derivation.leibniz, pderiv_formalSeriesExp ha, pderiv_formalSeriesExp hn, map_neg, smul_eq_mul, smul_eq_mul]
  ring

theorem eq_formalSeriesExp_of_pderiv_eq {a F : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) (h0 : constantCoeff F = 1)
    (hd : ∀ i, pderiv (R := ℂ_[p]) i F = F * pderiv (R := ℂ_[p]) i a) : F = formalSeriesExp a := by
  have hn : constantCoeff (-a) = 0 := by rw [map_neg, ha, neg_zero]
  have h1 : F * formalSeriesExp (-a) = 1 := by
    refine eq_one_of_pderiv_eq_zero (by rw [map_mul, h0, senJet_ex_const hn, mul_one]) fun i => ?_
    rw [Derivation.leibniz, hd, pderiv_formalSeriesExp hn, map_neg, smul_eq_mul, smul_eq_mul]
    ring
  linear_combination formalSeriesExp a * h1 - F * formalSeriesExp_mul_formalSeriesExp_neg ha

theorem formalSeriesExp_add {a b : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    formalSeriesExp (a + b) = formalSeriesExp a * formalSeriesExp b := by
  refine (eq_formalSeriesExp_of_pderiv_eq (by rw [map_add, ha, hb, add_zero])
    (by rw [map_mul, senJet_ex_const ha, senJet_ex_const hb, mul_one]) fun i => ?_).symm
  rw [Derivation.leibniz, pderiv_formalSeriesExp ha, pderiv_formalSeriesExp hb, map_add, smul_eq_mul, smul_eq_mul]
  ring

theorem seriesAction_formalSeriesExp (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) {a : padicComplexPowerSeries p h} (ha : constantCoeff a = 0) :
    semilinearSeriesAction₂ p act σ (formalSeriesExp a) = formalSeriesExp (semilinearSeriesAction₂ p act σ a) := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hm : PowerSeries.HasSubst (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [constantCoeff_map, ha, map_zero])
  have hact : ∀ F : padicComplexPowerSeries p h, semilinearSeriesAction₂ p act σ F = subst (fun i : Fin h =>
      MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1))
      (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) F) := fun F => rfl
  rw [hact, hact, formalSeriesExp, formalSeriesExp, PowerSeries.map_subst hs, PowerSeries.map_exp,
    subst_psub (hasSubst_inertiaAction_coordinates act σ) hm]

theorem constantCoeff_log_coordinate (i : Fin h) : constantCoeff (logOneAddX₂ p i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change logOneAddX₂ p i 0 = 0
  simp [logOneAddX₂]

theorem map_th_eq_formalSeriesExp_sum_log (y : Fin h → ℤ_[p]) :
    MvPowerSeries.map (rankOneBaseCp p).ι (th p y) = formalSeriesExp (∑ i, C ((rankOneBaseCp p).ι (y i)) * logOneAddX₂ p i) := by
  classical
  refine eq_formalSeriesExp_of_pderiv_eq ?_ ?_ fun m => ?_
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, constantCoeff_log_coordinate, mul_zero]
  · rw [constantCoeff_map, th, map_prod, Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _, map_one]
  · have h1 := congrArg (MvPowerSeries.map (rankOneBaseCp p).ι) (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) y m)
    rw [map_mul, map_mul, map_add, map_one, map_X, map_C, ← pderiv_map_padicInt_series] at h1
    have h2 : pderiv (R := ℂ_[p]) m (∑ i, C ((rankOneBaseCp p).ι (y i)) * logOneAddX₂ p i) =
        C ((rankOneBaseCp p).ι (y m)) * pderiv (R := ℂ_[p]) m (logOneAddX₂ p m) := by
      rw [map_sum, Finset.sum_eq_single m]
      · rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
      · intro b _ hb
        rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, pderiv_log_one_add_X_of_ne b m hb.symm, smul_zero]
      · simp
    have h3 := one_add_X_mul_pderiv_log_self (p := p) m
    rw [h2, th]
    linear_combination pderiv (R := ℂ_[p]) m (logOneAddX₂ p m) * h1 -
      pderiv (R := ℂ_[p]) m (MvPowerSeries.map (rankOneBaseCp p).ι (∏ j, onePlusXPadicPow p j (y j))) * h3

theorem senDerivation_formalSeriesExp {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) {a : padicComplexPowerSeries p (d + 1 + e)} (ha : constantCoeff a = 0) :
    senDerivation₂ p d e c t (formalSeriesExp a) = formalSeriesExp a * senDerivation₂ p d e c t a := by
  unfold senDerivation₂
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_formalSeriesExp ha]
  ring

theorem senDerivation_C {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (x : ℂ_[p]) : senDerivation₂ p d e c t (C x) = 0 := by
  unfold senDerivation₂
  exact Finset.sum_eq_zero fun i _ => by rw [pderiv_C, mul_zero]

end
end AbsoluteGrothendieck.W71.Sn
