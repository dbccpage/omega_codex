import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.RingMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Composition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogBoundedDerivation

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem invariantDerivation_pushforward_chain_rule {h h' : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (f : padicComplexPowerSeries p h) (k : Fin h') :
    invariantDerivationPadicComplex p k (ps_R σ0 M f) = ∑ i, C ((rankOneBaseCp p).ι (M i k)) * ps_R σ0 M (invariantDerivationPadicComplex p i f) := by
  have hm : ∀ (m : Fin h) (f : padicComplexPowerSeries p h), pderiv (R := ℂ_[p]) m (MvPowerSeries.map
      (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0) f) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0) (pderiv (R := ℂ_[p]) m f) := by
    intro m f
    ext J
    rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul]
    congr 1
    rw [map_add, map_natCast, map_one]
  have hc : pderiv (R := ℂ_[p]) k (ps_R σ0 M f) = ∑ i, ps_R σ0 M (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi M i) := by
    rw [ps_R, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
      AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain (ps_hs M) (ps_phi_const M)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm, RingHom.comp_apply, RingHom.coe_coe, coe_substAlgHom]
  simp only [invariantDerivationPadicComplex, powerSeriesPartialDeriv]
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_add, map_one, ps_R_X, mul_left_comm, ps_th_phi]
  ring

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

abbrev inertiaActionPowerSeriesHom (act : OpenInertiaAction p (d + 1 + e)) (σ : padicInertiaSubgroup p) : padicComplexPowerSeries p (d + 1 + e) →+* padicComplexPowerSeries p (d + 1 + e) :=
  ps_R (σ : padicAbsGaloisGroup p) (openActionMatrixEntry p act σ)

theorem actA_eq_inertiaActionPowerSeriesHom (σ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p (d + 1 + e)) : semilinearSeriesAction₂ p act σ f = inertiaActionPowerSeriesHom act σ f := by
  rw [actA_eq, ps_R_eq]

theorem polydiscAction_iA (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p (d + 1 + e)) : inertiaActionPowerSeriesHom act σ (iA p f) = iA p (openActionSubst p act σ f) := by
  rw [← ps_R_eq]
  exact semilinear_pushforward_map_iota _ _ f

theorem dth_polydiscAction (hHT : openActionHodgeTateData p d e act c up) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (k : Fin (d + 1))
    (f : padicComplexPowerSeries p (d + 1 + e)) :
    auxiliaryDerivationDatum p (c k) (inertiaActionPowerSeriesHom act σ f) = C (chi p (σ : padicAbsGaloisGroup p)) * inertiaActionPowerSeriesHom act σ (auxiliaryDerivationDatum p (c k) f) := by
  simp only [auxiliaryDerivationDatum, invariantDerivation_pushforward_chain_rule, map_sum, map_mul, ps_R_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sum_actionMatrix_mul_linearFormMatrix hHT σ hσ i (Fin.castAdd e k)
  simp only [linearFormMatrix, appendedLinearForms, cyclotomicEigenvalue, Fin.append_left] at h
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
  congr 2
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h

theorem dth_mul_leibniz {h : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) (f g : padicComplexPowerSeries p h) :
    auxiliaryDerivationDatum p φ (f * g) = f * auxiliaryDerivationDatum p φ g + g * auxiliaryDerivationDatum p φ f := by
  simp only [auxiliaryDerivationDatum, invariantDerivationPadicComplex, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dth_map_add {h : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) (f g : padicComplexPowerSeries p h) :
    auxiliaryDerivationDatum p φ (f + g) = auxiliaryDerivationDatum p φ f + auxiliaryDerivationDatum p φ g := by
  simp only [auxiliaryDerivationDatum, invariantDerivationPadicComplex, map_add, mul_add, Finset.sum_add_distrib]

theorem dth_C_eq_zero {h : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) (a : ℂ_[p]) : auxiliaryDerivationDatum p φ (C a : padicComplexPowerSeries p h) = 0 := by
  have : ∀ i : Fin h, powerSeriesPartialDeriv i (C a : padicComplexPowerSeries p h) = 0 := fun i => (powerSeriesPartialDeriv i).map_algebraMap a
  simp [auxiliaryDerivationDatum, invariantDerivationPadicComplex, this]

theorem invariantDerivation_comm {h : ℕ} (i j : Fin h) (f : padicComplexPowerSeries p h) :
    invariantDerivationPadicComplex p i (invariantDerivationPadicComplex p j f) = invariantDerivationPadicComplex p j (invariantDerivationPadicComplex p i f) := by
  by_cases hij : i = j
  · rw [hij]
  have hc : pderiv (R := ℂ_[p]) i (pderiv (R := ℂ_[p]) j f) = pderiv (R := ℂ_[p]) j (pderiv (R := ℂ_[p]) i f) := by
    ext I
    simp only [coeff_pderiv, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij),
      add_zero, add_right_comm I]
    ring
  simp only [invariantDerivationPadicComplex, powerSeriesPartialDeriv, Derivation.leibniz, smul_eq_mul, map_add, Derivation.map_one_eq_zero, hc,
    pderiv_X_of_ne hij, pderiv_X_of_ne (Ne.symm hij)]
  ring

theorem dth_dth_comm {h : ℕ} (φ ψ : padicRationalSpace p h →+ ℂ_[p]) (f : padicComplexPowerSeries p h) :
    auxiliaryDerivationDatum p φ (auxiliaryDerivationDatum p ψ f) = auxiliaryDerivationDatum p ψ (auxiliaryDerivationDatum p φ f) := by
  have h1 : ∀ (i : Fin h) (χ : padicRationalSpace p h →+ ℂ_[p]), invariantDerivationPadicComplex p i (auxiliaryDerivationDatum p χ f) =
      ∑ j, C (χ (Pi.single j 1)) * invariantDerivationPadicComplex p i (invariantDerivationPadicComplex p j f) := by
    intro i χ
    have hC : ∀ a : ℂ_[p], powerSeriesPartialDeriv i (C a : padicComplexPowerSeries p h) = 0 := fun a => (powerSeriesPartialDeriv i).map_algebraMap a
    rw [auxiliaryDerivationDatum, invariantDerivationPadicComplex, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hC, smul_zero, add_zero, smul_eq_mul, mul_left_comm]
    rfl
  show ∑ i, C (φ (Pi.single i 1)) * invariantDerivationPadicComplex p i (auxiliaryDerivationDatum p ψ f) = ∑ i, C (ψ (Pi.single i 1)) * invariantDerivationPadicComplex p i (auxiliaryDerivationDatum p φ f)
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [invariantDerivation_comm]; ring

end
end AbsoluteGrothendieck.TransportRankOne.Fl
