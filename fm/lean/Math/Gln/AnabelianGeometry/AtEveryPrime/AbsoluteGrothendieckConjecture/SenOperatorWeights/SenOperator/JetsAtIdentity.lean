import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetsAtIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem coeff_senOperator_jet_at_one (hS : SenAtEveryPrime p act N U T) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (v : Fin R → padicComplexPowerSeries p h) (w : ℤ) (k : ℕ)
    (hσ : ∀ σ ∈ H, ∀ r I, multiIndexTotalDegree I ≤ k →
      coeff I (semilinearVectorAction₂ p act U σ v r) = chi p (σ : padicAbsGaloisGroup p) ^ w * coeff I (v r)) :
    ∀ r I, multiIndexTotalDegree I ≤ k → coeff I (SenOperatorOnVectors p N T v r) = (w : ℂ_[p]) * coeff I (v r) := by
  intro r I hI
  obtain ⟨hv', hZ⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 v
  set v' := jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k v) with hv'def
  have hcv : ∀ r K, multiIndexTotalDegree K ≤ k → coeff K (v' r) = coeff K (v r) := fun r K hK =>
    (Z_coeff_eq k (hZ r) hK).symm
  have hcore := (jet_tor (m := 0) (z := 0) (fun i => by simpa using (radius_pos_and_lt_one (p := p) 0).1.le) k hS (n := 0)
    (fun i => by simp)).2 ⟨v', hv'⟩ w H hH fun σ hσH => by
      funext rK
      obtain ⟨l, K, hK⟩ := rK
      have hK' := mem_multiIndicesDegreeLe_iff.1 hK
      simp only [jetCoeffsAt, Pi.smul_apply, smul_eq_mul, taylorCoeffAt_zero_eq_coeff]
      have hd : mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ v l - semilinearVectorAction₂ p act U σ v' l) := by
        rw [← Pi.sub_apply, actV_sub]
        exact Z_actV k act U σ _ (fun r => hZ r) l
      rw [← Z_coeff_eq k hd hK', hσ σ hσH l K hK', hcv l K hK']
  have e2 := congrFun hcore (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
  simp only [jetCoeffsAt, Pi.smul_apply, smul_eq_mul, taylorCoeffAt_zero_eq_coeff] at e2
  have hd : mvSeriesVanishesToOrder k (SenOperatorOnVectors p N T v r - SenOperatorOnVectors p N T v' r) := by
    rw [← Pi.sub_apply, ← senOperatorOnVectors_sub]
    exact senOperator_preserves_vanishing_order k _ (fun r => hZ r) r
  rw [Z_coeff_eq k hd hI, e2, hcv r I hI]

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
