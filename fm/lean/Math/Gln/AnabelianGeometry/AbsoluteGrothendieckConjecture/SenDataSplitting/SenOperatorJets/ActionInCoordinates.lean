import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.CoordinateAutomorphism

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

def coordinateWeights (x : ℂ_[p]) : Fin (d + 1 + e) → ℂ_[p] := Fin.append (fun _ : Fin (d + 1) => x) (fun _ : Fin e => 1)

def thetaDegree (α : Fin (d + 1 + e) →₀ ℕ) : ℕ := ∑ j : Fin (d + 1), α (Fin.castAdd e j)

def partialEulerOperator (g : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ j : Fin (d + 1), X (Fin.castAdd e j) * pderiv (R := ℂ_[p]) (Fin.castAdd e j) g

theorem coeff_X_mul_pderiv_coordinates {h : ℕ} (m : Fin h) (g : padicComplexPowerSeries p h) (α : Fin h →₀ ℕ) :
    coeff α (X m * pderiv (R := ℂ_[p]) m g) = (α m : ℂ_[p]) * coeff α g := by
  classical
  rw [X_def, coeff_monomial_mul]
  by_cases hle : Finsupp.single m 1 ≤ α
  · rw [if_pos hle, one_mul, coeff_pderiv, tsub_add_cancel_of_le hle]
    have : (α - Finsupp.single m 1 : Fin h →₀ ℕ) m + 1 = α m := by
      have := hle m
      simp only [Finsupp.single_eq_same] at this
      simp
      omega
    rw [mul_comm]
    congr 1
    exact_mod_cast this
  · rw [if_neg hle]
    have : α m = 0 := by
      by_contra hc
      apply hle
      rw [Finsupp.single_le_iff]
      omega
    rw [this]
    simp

theorem coeff_eulerOperator_eq_thetaDegree_mul (g : padicComplexPowerSeries p (d + 1 + e)) (α : Fin (d + 1 + e) →₀ ℕ) :
    coeff α (partialEulerOperator g) = (thetaDegree α : ℂ_[p]) * coeff α g := by
  unfold partialEulerOperator thetaDegree
  rw [map_sum]
  simp_rw [coeff_X_mul_pderiv_coordinates]
  rw [← Finset.sum_mul]
  push_cast
  rfl

theorem finsupp_prod_coordinateWeights_pow (x : ℂ_[p]) (α : Fin (d + 1 + e) →₀ ℕ) :
    (α.prod fun s m => coordinateWeights (e := e) x s ^ m) = x ^ thetaDegree α := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_add]
  simp only [coordinateWeights, Fin.append_left, Fin.append_right, one_pow, Finset.prod_const_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

theorem subst_C_mul_eq_subst_rescale {h : ℕ} {Y : Fin h → padicComplexPowerSeries p h} (hY : HasSubst Y) (lam : Fin h → ℂ_[p])
    (G : padicComplexPowerSeries p h) : subst (fun k => C (lam k) * Y k) G = subst Y (rescale lam G) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X lam) hY]
  congr 1
  funext k
  rw [Pi.smul_apply', smul_eq_C_mul, ← coe_substAlgHom hY, map_mul, coe_substAlgHom, subst_C, subst_X hY]

variable {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem seriesAction_append_coordinates (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (k : Fin (d + 1 + e)) :
    semilinearSeriesAction₂ p act σ (Fin.append th u k) = C (coordinateWeights ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) k) * Fin.append th u k := by
  obtain ⟨h1, h2⟩ := action_logarithmSolution_eq_cyclotomic hHT hL σ hσ
  induction k using Fin.addCases with
  | left j => simp only [coordinateWeights, Fin.append_left]; exact h1 j
  | right l => simp only [coordinateWeights, Fin.append_right, map_one, one_mul]; exact h2 l

theorem seriesAction_subst_append_coordinates (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (g : padicComplexPowerSeries p (d + 1 + e)) :
    semilinearSeriesAction₂ p act σ (subst (Fin.append th u) g) = subst (Fin.append th u)
      (rescale (coordinateWeights ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)))
        (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) g)) := by
  have hY := hasSubst_append_of_logId hHT hL
  set sg := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hsg
  set a := (fun i : Fin (d + 1 + e) =>
      MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1)) with ha_def
  have ha : HasSubst a := by
    refine hasSubst_of_constantCoeff_zero fun i => ?_
    rw [ha_def, constantCoeff_map, map_sub, map_one, map_prod,
      Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _, sub_self, map_zero]
  have hact : ∀ F : padicComplexPowerSeries p (d + 1 + e), semilinearSeriesAction₂ p act σ F = subst a (MvPowerSeries.map sg F) := by
    intro F
    unfold semilinearSeriesAction₂
    rfl
  rw [hact, map_subst hY, subst_comp_subst_apply (hY.map sg) ha, ← subst_C_mul_eq_subst_rescale hY]
  congr 1
  funext k
  rw [← hact, seriesAction_append_coordinates hHT hL σ hσ k]

theorem E_phi (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (g : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (subst (Fin.append th u) g) = subst (Fin.append th u) (partialEulerOperator g) := by
  have hY := hasSubst_append_of_logId hHT hL
  obtain ⟨hE1, hE2⟩ := derivation_E_logarithmSolution hHT hL
  have hEY : ∀ k, senDerivation₂ p d e c th (Fin.append th u k) =
      ∑ i, (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j) * pderiv (R := ℂ_[p]) i (Fin.append th u k) :=
    fun k => rfl
  have e0 : ∀ i, (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j) * pderiv (R := ℂ_[p]) i (subst (Fin.append th u) g) =
      ∑ k, (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j) *
        (subst (Fin.append th u) (pderiv (R := ℂ_[p]) k g) * pderiv (R := ℂ_[p]) i (Fin.append th u k)) := fun i => by
    rw [pderiv_subst_chain_rule₂ hY g i, Finset.mul_sum _ _ ((1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j))]
  unfold senDerivation₂
  simp only [e0]
  rw [Finset.sum_comm]
  have e1 : ∀ k, ∑ i, (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j) *
      (subst (Fin.append th u) (pderiv (R := ℂ_[p]) k g) * pderiv (R := ℂ_[p]) i (Fin.append th u k)) =
      subst (Fin.append th u) (pderiv (R := ℂ_[p]) k g) * senDerivation₂ p d e c th (Fin.append th u k) := by
    intro k
    rw [hEY, Finset.mul_sum _ _ (subst (Fin.append th u) (pderiv (R := ℂ_[p]) k g))]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [e1]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hE1, hE2, mul_zero, Finset.sum_const_zero, add_zero]
  unfold partialEulerOperator
  rw [← coe_substAlgHom hY, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, coe_substAlgHom, subst_X hY, Fin.append_left, mul_comm]

end
end AbsoluteGrothendieck.W71.Sn
