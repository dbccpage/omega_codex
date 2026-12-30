import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.ConstantSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Act

variable {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)

theorem seriesAction_X_eq_actionOnVariable (s : Fin h) : inertiaPowerSeriesAction p act σ (X s) = AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable act σ s := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.seriesActionRingHom₂, RingHom.comp_apply, map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
    subst_X (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable_hasSubst act σ)]

theorem seriesAction_map_mul (f g : padicComplexPowerSeries p h) :
    inertiaPowerSeriesAction p act σ (f * g) = inertiaPowerSeriesAction p act σ f * inertiaPowerSeriesAction p act σ g := by
  simp only [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, map_mul]

theorem actA_add (f g : padicComplexPowerSeries p h) :
    inertiaPowerSeriesAction p act σ (f + g) = inertiaPowerSeriesAction p act σ f + inertiaPowerSeriesAction p act σ g := by
  simp only [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, map_add]

theorem seriesAction_map_sum {ι : Type*} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) :
    inertiaPowerSeriesAction p act σ (∑ i ∈ s, f i) = ∑ i ∈ s, inertiaPowerSeriesAction p act σ (f i) := by
  simp only [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, map_sum]

theorem seriesAction_map_one : inertiaPowerSeriesAction p act σ 1 = 1 := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, map_one]

theorem seriesAction_C (a : ℂ_[p]) : inertiaPowerSeriesAction p act σ (C a) = C (σ • a) := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.seriesActionRingHom₂_C]

theorem pderiv_mapσ (i : Fin h) (f : padicComplexPowerSeries p h) :
    pderiv (R := ℂ_[p]) i (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (pderiv (R := ℂ_[p]) i f) := by
  ext n
  rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]

theorem pderiv_actA (i : Fin h) (f : padicComplexPowerSeries p h) :
    pderiv (R := ℂ_[p]) i (inertiaPowerSeriesAction p act σ f) =
      ∑ j, inertiaPowerSeriesAction p act σ (pderiv (R := ℂ_[p]) j f) *
        pderiv (R := ℂ_[p]) i (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable act σ j) := by
  simp only [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.seriesActionRingHom₂, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rw [AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable_hasSubst act σ)
    (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable_const act σ)]
  simp only [pderiv_mapσ]

theorem multiplicativeInvariantDeriv_actA (i : Fin h) (f : padicComplexPowerSeries p h) :
    multiplicativeInvariantDeriv p i (inertiaPowerSeriesAction p act σ f) =
      ∑ j, C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ j i)) * inertiaPowerSeriesAction p act σ (multiplicativeInvariantDeriv p j f) := by
  unfold multiplicativeInvariantDeriv
  rw [pderiv_actA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [seriesAction_map_mul, actA_add, seriesAction_X_eq_actionOnVariable, seriesAction_map_one]
  have := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.one_add_X_mul_pderiv_action_X act σ j i
  calc (1 + X i) * (inertiaPowerSeriesAction p act σ (pderiv (R := ℂ_[p]) j f) *
        pderiv (R := ℂ_[p]) i (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable act σ j))
      = inertiaPowerSeriesAction p act σ (pderiv (R := ℂ_[p]) j f) *
        ((1 + X i) * pderiv (R := ℂ_[p]) i (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable act σ j)) := by ring
    _ = _ := by rw [this]; ring

end Act

section Coord

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem logCoordDeriv_actA (hHT : isHodgeTateDatum p d e act c up) (σ : padicInertiaSubgroup p) (k : Fin (d + 1 + e))
    (f : padicComplexPowerSeries p (d + 1 + e)) :
    logCoordDeriv p c up k (inertiaPowerSeriesAction p act σ f) =
      C (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.cyclotomicEigenvalue d e σ k) * inertiaPowerSeriesAction p act σ (logCoordDeriv p c up k f) := by
  unfold logCoordDeriv
  simp only [multiplicativeInvariantDeriv_actA, Finset.mul_sum, seriesAction_map_sum, seriesAction_map_mul, seriesAction_C]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hM := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix_act hHT σ j k
  calc ∑ i, C (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up i k) *
        (C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ j i)) * inertiaPowerSeriesAction p act σ (multiplicativeInvariantDeriv p j f))
      = C (∑ i, (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ j i) * AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up i k) *
          inertiaPowerSeriesAction p act σ (multiplicativeInvariantDeriv p j f) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        ring
    _ = _ := by rw [hM, map_mul]; ring

end Coord

section Der

variable {h : ℕ}

theorem multiplicativeInvariantDeriv_add (i : Fin h) (f g : padicComplexPowerSeries p h) :
    multiplicativeInvariantDeriv p i (f + g) = multiplicativeInvariantDeriv p i f + multiplicativeInvariantDeriv p i g := by
  unfold multiplicativeInvariantDeriv; rw [map_add, mul_add]

theorem invariantDeriv_C_mul (i : Fin h) (a : ℂ_[p]) (f : padicComplexPowerSeries p h) :
    multiplicativeInvariantDeriv p i (C a * f) = C a * multiplicativeInvariantDeriv p i f := by
  unfold multiplicativeInvariantDeriv
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  ring

theorem multiplicativeInvariantDeriv_mul (i : Fin h) (f g : padicComplexPowerSeries p h) :
    multiplicativeInvariantDeriv p i (f * g) = multiplicativeInvariantDeriv p i f * g + f * multiplicativeInvariantDeriv p i g := by
  unfold multiplicativeInvariantDeriv
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem multiplicativeInvariantDeriv_sum {ι : Type*} (s : Finset ι) (i : Fin h) (f : ι → padicComplexPowerSeries p h) :
    multiplicativeInvariantDeriv p i (∑ x ∈ s, f x) = ∑ x ∈ s, multiplicativeInvariantDeriv p i (f x) := by
  unfold multiplicativeInvariantDeriv; rw [map_sum, Finset.mul_sum]

theorem mvPowerSeries_pderiv_comm (i m : Fin h) (f : padicComplexPowerSeries p h) :
    pderiv (R := ℂ_[p]) i (pderiv (R := ℂ_[p]) m f) = pderiv (R := ℂ_[p]) m (pderiv (R := ℂ_[p]) i f) := by
  classical
  ext n
  simp only [coeff_pderiv]
  rw [show n + Finsupp.single i 1 + Finsupp.single m 1 = n + Finsupp.single m 1 + Finsupp.single i 1 by
    abel]
  by_cases him : i = m
  · subst him; ring
  · simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg him, if_neg (Ne.symm him), add_zero]
    ring

theorem multiplicativeInvariantDeriv_comm (i m : Fin h) (f : padicComplexPowerSeries p h) :
    multiplicativeInvariantDeriv p i (multiplicativeInvariantDeriv p m f) = multiplicativeInvariantDeriv p m (multiplicativeInvariantDeriv p i f) := by
  classical
  unfold multiplicativeInvariantDeriv
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    map_add, map_add, pderiv_one, pderiv_one, zero_add, zero_add, pderiv_X, pderiv_X,
    mvPowerSeries_pderiv_comm i m]
  by_cases him : i = m
  · subst him; ring
  · rw [Pi.single_eq_of_ne him, Pi.single_eq_of_ne (Ne.symm him)]
    ring

theorem invariantDeriv_mulPPullbackCp (i : Fin h) (f : padicComplexPowerSeries p h) :
    multiplicativeInvariantDeriv p i (mulPPullbackCp p f) = C (p : ℂ_[p]) * mulPPullbackCp p (multiplicativeInvariantDeriv p i f) := by
  unfold multiplicativeInvariantDeriv
  rw [mulPPullbackCp, pderiv_mulPPullback_chain_rule, mulPPullbackCp, mulPPullback_mul, mulPPullback_oneX,
    ← pow_prime_pred_mul_self (p := p) (1 + X i)]
  ring

end Der

section Coord2

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {uu : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem logCoordDeriv_C_mul (k : Fin (d + 1 + e)) (a : ℂ_[p]) (f : padicComplexPowerSeries p (d + 1 + e)) :
    logCoordDeriv p c up k (C a * f) = C a * logCoordDeriv p c up k f := by
  unfold logCoordDeriv
  simp only [invariantDeriv_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem logCoordDeriv_add (k : Fin (d + 1 + e)) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    logCoordDeriv p c up k (f + g) = logCoordDeriv p c up k f + logCoordDeriv p c up k g := by
  unfold logCoordDeriv
  simp only [multiplicativeInvariantDeriv_add, mul_add, Finset.sum_add_distrib]

theorem logCoordDeriv_mul (k : Fin (d + 1 + e)) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    logCoordDeriv p c up k (f * g) = logCoordDeriv p c up k f * g + f * logCoordDeriv p c up k g := by
  unfold logCoordDeriv
  simp only [multiplicativeInvariantDeriv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

theorem logCoordDeriv_sum {ι : Type*} (s : Finset ι) (k : Fin (d + 1 + e)) (f : ι → padicComplexPowerSeries p (d + 1 + e)) :
    logCoordDeriv p c up k (∑ x ∈ s, f x) = ∑ x ∈ s, logCoordDeriv p c up k (f x) := by
  unfold logCoordDeriv
  simp only [multiplicativeInvariantDeriv_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem multiplicativeInvariantDeriv_log (i q : Fin (d + 1 + e)) :
    multiplicativeInvariantDeriv p i (logOneAddX₂ p q) = if i = q then 1 else 0 := by
  unfold multiplicativeInvariantDeriv
  split_ifs with hiq
  · subst hiq; exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.one_add_X_mul_pderiv_log_self i
  · rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.pderiv_log_one_add_X_of_ne q i hiq, mul_zero]

theorem logCoordDeriv_Y (hHT : isHodgeTateDatum p d e act c up) (k q : Fin (d + 1 + e)) :
    logCoordDeriv p c up k (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.invMatrixLogCoordinate c up q) = if q = k then 1 else 0 := by
  classical
  rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.invMatrixLogCoordinate, logCoordDeriv_sum]
  have hlog : ∀ m, logCoordDeriv p c up k (logOneAddX₂ p m) = C (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up m k) := by
    intro m
    unfold logCoordDeriv
    simp only [multiplicativeInvariantDeriv_log, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  simp only [logCoordDeriv_C_mul, hlog, ← map_mul]
  rw [← map_sum, ← Matrix.mul_apply, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv_mul hHT, Matrix.one_apply]
  split_ifs <;> simp

theorem logCoordDeriv_E (hHT : isHodgeTateDatum p d e act c up) (hlog : isLogHodgeTateDecomposition p d e c up th uu)
    (k : Fin (d + 1 + e)) (f : padicComplexPowerSeries p (d + 1 + e)) :
    logCoordDeriv p c up k (senDerivation₂ p d e c th f) =
      senDerivation₂ p d e c th (logCoordDeriv p c up k f) + C (coordinateWeight p d e k) * logCoordDeriv p c up k f := by
  classical
  have hE : ∀ g, senDerivation₂ p d e c th g =
      ∑ i, (∑ j, C (c j (Pi.single i 1)) * th j) * multiplicativeInvariantDeriv p i g := by
    intro g
    unfold senDerivation₂ multiplicativeInvariantDeriv
    refine Finset.sum_congr rfl fun i _ => by ring
  have hth : ∀ j, logCoordDeriv p c up k (th j) = if Fin.castAdd e j = k then 1 else 0 := by
    intro j
    rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.th_eq_logCoordinate_castAdd hHT hlog j, logCoordDeriv_Y hHT]
  have hcomm : ∀ i, logCoordDeriv p c up k (multiplicativeInvariantDeriv p i f) = multiplicativeInvariantDeriv p i (logCoordDeriv p c up k f) := by
    intro i
    unfold logCoordDeriv
    rw [multiplicativeInvariantDeriv_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [invariantDeriv_C_mul, multiplicativeInvariantDeriv_comm]
  rw [hE, hE, logCoordDeriv_sum]
  simp only [logCoordDeriv_mul, hcomm, Finset.sum_add_distrib]
  suffices key : ∑ x, logCoordDeriv p c up k (∑ j, C ((c j) (Pi.single x 1)) * th j) *
      multiplicativeInvariantDeriv p x f = C (coordinateWeight p d e k) * logCoordDeriv p c up k f by
    rw [key]
    exact add_comm _ _
  simp only [logCoordDeriv_sum, logCoordDeriv_C_mul, hth, mul_ite, mul_one, mul_zero]
  induction k using Fin.addCases with
  | left j0 =>
    simp only [Fin.castAdd_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show coordinateWeight p d e (Fin.castAdd e j0) = 1 by simp [coordinateWeight], map_one, one_mul]
    unfold logCoordDeriv
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix_left]
  | right l =>
    have hne : ∀ j, Fin.castAdd e j ≠ Fin.natAdd (d + 1) l := fun j h' =>
      AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.natAdd_ne_castAdd₂ j l h'.symm
    simp only [hne, if_false, Finset.sum_const_zero, zero_mul]
    rw [show coordinateWeight p d e (Fin.natAdd (d + 1) l) = 0 by simp [coordinateWeight], map_zero, zero_mul]

variable (p) in
theorem logCoordDeriv_commutation : logCoordDerivCommutation p := by
  intro d e act c up th uu hHT hlog k f
  refine ⟨fun σ => logCoordDeriv_actA hHT σ k f, logCoordDeriv_E hHT hlog k f, ?_⟩
  unfold logCoordDeriv
  simp only [invariantDeriv_mulPPullbackCp]
  simp only [mulPPullbackCp, mulPPullback_sum, mulPPullback_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

end Coord2

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
