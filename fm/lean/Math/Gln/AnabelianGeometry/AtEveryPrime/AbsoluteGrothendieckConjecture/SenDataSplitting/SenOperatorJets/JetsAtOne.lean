import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetsAtOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetEigenvectors

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem thetaEigenvalueOnJets_at_one_atEveryPrime : ThetaEigenvalueOnJetsAtEveryPrime p := by
  intro hp3 d e R act c up U T hB H v w k hH hσ t u hL r I hI
  obtain ⟨hv', hZ⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 v
  set v' := jetPolynomial (0 : Fin (d + 1 + e) → ℂ_[p]) (jetCoeffsAt 0 k v) with hv'def
  have hcv : ∀ r K, multiIndexTotalDegree K ≤ k → coeff K (v' r) = coeff K (v r) := fun r K hK =>
    (Z_coeff_eq k (hZ r) hK).symm
  have hsig : ∀ σ ∈ H, jetCoeffsAt 0 k (semilinearVectorAction₂ p act U σ v') =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • jetCoeffsAt 0 k v' := by
    intro σ hσH
    funext rK
    obtain ⟨l, K, hK⟩ := rK
    have hK' := mem_multiIndicesDegreeLe_iff.1 hK
    simp only [jetCoeffsAt, Pi.smul_apply, smul_eq_mul, taylorCoeffAt_zero_eq_coeff]
    have hd : mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ v l - semilinearVectorAction₂ p act U σ v' l) := by
      rw [← Pi.sub_apply, actV_sub]
      exact Z_actV k act U σ _ (fun r => hZ r) l
    have e1 : coeff K (semilinearVectorAction₂ p act U σ v' l) = coeff K (semilinearVectorAction₂ p act U σ v l) :=
      (Z_coeff_eq k hd hK').symm
    rw [e1, hσ σ hσH l K hK', hcv l K hK', chi_inertia_eq_iota_chi]
  have hcore := jetAt_senOperator_eq_smul_of_weight_atEveryPrime hp3 hB hH v' hv' w k hsig hL
  have e2 := congrFun hcore (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
  simp only [jetCoeffsAt, Pi.smul_apply, smul_eq_mul, taylorCoeffAt_zero_eq_coeff] at e2
  have hd : mvSeriesVanishesToOrder k ((senDerivation₂ p d e c t (v r) + T.mulVec v r) - (senDerivation₂ p d e c t (v' r) + T.mulVec v' r)) := by
    have : (senDerivation₂ p d e c t (v r) + T.mulVec v r) - (senDerivation₂ p d e c t (v' r) + T.mulVec v' r) =
        senDerivation₂ p d e c t (v r - v' r) + T.mulVec (v - v') r := by
      rw [senDerivation_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
    rw [this]
    exact mvSeriesVanishesToOrder_add k _ _ (mvSeriesVanishesToOrder_senDerivation hB.1 hL k _ (hZ r)) (Z_mulVec k T _ (fun r => hZ r) r)
  have e3 := Z_coeff_eq k hd hI
  rw [e3, e2, hcv r I hI]

end

end AbsoluteGrothendieck.W71.Sn
