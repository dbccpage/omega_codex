import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetsAtOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity

namespace AbsoluteGrothendieck.W71.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn
  MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem hasSubst_inertiaAction_map_prod_sub_one (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) :
    HasSubst (fun i : Fin h => MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, map_sub, map_one, map_prod,
      Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _, sub_self, map_zero]

def jetInertiaActionRingHom (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h :=
  (substAlgHom (R := ℂ_[p]) (hasSubst_inertiaAction_map_prod_sub_one act σ)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ))

theorem jetInertiaActionRingHom_apply (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) :
    jetInertiaActionRingHom act σ f = semilinearSeriesAction₂ p act σ f := by
  have hc : (fun I => σ • coeff I f : padicComplexPowerSeries p h) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f := by
    refine MvPowerSeries.ext fun I => ?_
    rw [coeff_map]
    rfl
  simp only [jetInertiaActionRingHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_substAlgHom, semilinearSeriesAction₂]
  rw [hc]

theorem actH_C (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (a : ℂ_[p]) : jetInertiaActionRingHom act σ (C a) = C (σ • a) := by
  rw [jetInertiaActionRingHom, RingHom.comp_apply, MvPowerSeries.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, subst_C]
  rfl

theorem actH_map (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    jetInertiaActionRingHom act σ (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) = MvPowerSeries.map (GaussFieldAbelConverse.zc p) (openActionSubst p act σ f) := by
  rw [jetInertiaActionRingHom_apply, AbsoluteGrothendieck.W71.Ch.map_substAction_eq_inertiaAction_map]

theorem integral_taylor_zero_eq_zc_coeff (f : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) : padicSeriesTaylorCoeff p 0 f I = GaussFieldAbelConverse.zc p (coeff I f) := by
  unfold padicSeriesTaylorCoeff
  rw [tsum_eq_single I]
  · simp [AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
  · intro J hJ
    obtain ⟨i, hi⟩ : ∃ i, J i ≠ I i := by
      by_contra hc
      push Not at hc
      exact hJ (Finsupp.ext hc)
    by_cases hle : I i ≤ J i
    · have hpos : 0 < J i - I i := by omega
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hpos.ne']), mul_zero]
    · have : (J i).choose (I i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [this]), mul_zero]

def integralSeriesCombination {N K R : ℕ} (cc : Fin N → Fin K → ℂ_[p]) (mm : Fin N → Fin K → Fin R → padicIntMvPowerSeries p h) (l : Fin N)
    (r : Fin R) : padicComplexPowerSeries p h :=
  ∑ q, C (cc l q) * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (mm l q r)

theorem M_coeff {N K R : ℕ} (cc : Fin N → Fin K → ℂ_[p]) (mm : Fin N → Fin K → Fin R → padicIntMvPowerSeries p h)
    (l : Fin N) (r : Fin R) (I : Fin h →₀ ℕ) :
    coeff I (integralSeriesCombination cc mm l r) = ∑ q, cc l q * GaussFieldAbelConverse.zc p (coeff I (mm l q r)) := by
  simp only [integralSeriesCombination, map_sum, coeff_C_mul, coeff_map]

theorem actV_M {N K R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (cc : Fin N → Fin K → ℂ_[p]) (mm : Fin N → Fin K → Fin R → padicIntMvPowerSeries p h) (l : Fin N)
    (r : Fin R) : semilinearVectorAction₂ p act U σ (integralSeriesCombination cc mm l) r =
      ∑ q, C (σ • cc l q) * MvPowerSeries.map (GaussFieldAbelConverse.zc p) ((U σ).mulVec (fun i => openActionSubst p act σ (mm l q i)) r) := by
  simp only [semilinearVectorAction₂, Matrix.mulVec, dotProduct, cocycleOverPadicComplex, Matrix.map_apply, integralSeriesCombination, ← jetInertiaActionRingHom_apply,
    map_sum, map_mul, actH_C, actH_map, AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.W71.Js
