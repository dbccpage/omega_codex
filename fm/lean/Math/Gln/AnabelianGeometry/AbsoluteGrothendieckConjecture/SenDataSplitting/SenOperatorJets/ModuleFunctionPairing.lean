import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.FunctionJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetsAtOne

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem hasSubst_inertiaAction_coordinates (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : HasSubst (fun i : Fin h =>
    MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1)) := by
  refine hasSubst_of_constantCoeff_zero fun i => ?_
  rw [constantCoeff_map, map_sub, map_one, map_prod,
    Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _, sub_self, map_zero]

def seriesInertiaActionRingHom (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h :=
  (substAlgHom (R := ℂ_[p]) (hasSubst_inertiaAction_coordinates act σ)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ))

theorem seriesInertiaActionRingHom_apply (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (F : padicComplexPowerSeries p h) :
    seriesInertiaActionRingHom act σ F = semilinearSeriesAction₂ p act σ F := by
  simp only [seriesInertiaActionRingHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]
  rfl

theorem seriesAction_mul (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f g : padicComplexPowerSeries p h) :
    semilinearSeriesAction₂ p act σ (f * g) = semilinearSeriesAction₂ p act σ f * semilinearSeriesAction₂ p act σ g := by
  simp only [← seriesInertiaActionRingHom_apply, map_mul]

theorem actA_sum (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) {ι : Type} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) :
    semilinearSeriesAction₂ p act σ (∑ i ∈ s, f i) = ∑ i ∈ s, semilinearSeriesAction₂ p act σ (f i) := by
  simp only [← seriesInertiaActionRingHom_apply, map_sum]

theorem seriesAction_C₂ (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (a : ℂ_[p]) :
    semilinearSeriesAction₂ p act σ (C a) = C (σ • a) := by
  rw [← seriesInertiaActionRingHom_apply]
  simp only [seriesInertiaActionRingHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom, MvPowerSeries.map_C, subst_C]
  rfl

theorem senDerivation_mul {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f * g) = senDerivation₂ p d e c th f * g + f * senDerivation₂ p d e c th g := by
  unfold senDerivation₂
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem senDerivation_sum {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) {ι : Type} (s : Finset ι) (f : ι → padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (∑ i ∈ s, f i) = ∑ i ∈ s, senDerivation₂ p d e c th (f i) := by
  unfold senDerivation₂
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem senDerivation_pairing_sub_eq_sum {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (F v : Fin R → padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (∑ r, F r * v r) - ∑ r, F r * (senDerivation₂ p d e c th (v r) + T.mulVec v r) =
      ∑ l, (senDerivation₂ p d e c th (F l) - ∑ r, T r l * F r) * v l := by
  rw [senDerivation_sum]
  simp_rw [senDerivation_mul]
  simp only [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun r l => F r * (T r l * v l))]
  have : ∀ l, ∑ r, F r * (T r l * v l) = ∑ r, T r l * F r * v l := fun l =>
    Finset.sum_congr rfl fun r _ => by ring
  simp_rw [this]
  ring

theorem integral_taylor_zero_eq_iota_coeff (m : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) :
    padicSeriesTaylorCoeff p (0 : Fin h → ℂ_[p]) m I = (rankOneBaseCp p).ι (coeff I m) := by
  rw [AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.taylorSeries_apply_eq_taylorCoeffAt, taylorCoeffAt_zero_eq_coeff, coeff_map]

end
end AbsoluteGrothendieck.W71.Sn
