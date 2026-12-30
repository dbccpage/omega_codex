import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetEigenvectors

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem actA_sub (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f g : padicComplexPowerSeries p h) :
    semilinearSeriesAction₂ p act σ (f - g) = semilinearSeriesAction₂ p act σ f - semilinearSeriesAction₂ p act σ g := by
  have ha : HasSubst (fun i : Fin h =>
      MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1)) := by
    refine hasSubst_of_constantCoeff_zero fun i => ?_
    rw [constantCoeff_map, map_sub, map_one, map_prod,
      Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _, sub_self, map_zero]
  unfold semilinearSeriesAction₂
  have hfg : (fun I => σ • coeff I (f - g) : padicComplexPowerSeries p h) =
      (fun I => σ • coeff I f : padicComplexPowerSeries p h) - (fun I => σ • coeff I g : padicComplexPowerSeries p h) := by
    funext I
    change σ • coeff I (f - g) = σ • coeff I f - σ • coeff I g
    rw [map_sub]
    exact smul_sub (σ : padicInertiaSubgroup p) _ _
  exact (congrArg (subst _) hfg).trans (subst_sub ha _ _)

theorem actV_sub {R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (v v' : Fin R → padicComplexPowerSeries p h) :
    semilinearVectorAction₂ p act U σ v - semilinearVectorAction₂ p act U σ v' = semilinearVectorAction₂ p act U σ (v - v') := by
  unfold semilinearVectorAction₂
  rw [← Matrix.mulVec_sub]
  congr 1
  funext i
  rw [Pi.sub_apply, Pi.sub_apply, actA_sub]

theorem senDerivation_sub {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f - g) = senDerivation₂ p d e c th f - senDerivation₂ p d e c th g := by
  simp only [senDerivation₂, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem Z_coeff_eq (k : ℕ) {f g : padicComplexPowerSeries p h} (hfg : mvSeriesVanishesToOrder k (f - g)) {I : Fin h →₀ ℕ}
    (hI : multiIndexTotalDegree I ≤ k) : coeff I f = coeff I g := by
  have := hfg I hI
  rwa [map_sub, sub_eq_zero] at this

theorem chi_inertia_eq_iota_chi (σ : padicInertiaSubgroup p) : chi p (σ : padicAbsGaloisGroup p) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) := rfl

theorem thetaEigenvalueOnJets_at_one : ThetaEigenvalueOnJets p := by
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
  have hcore := jetAt_senOperator_eq_smul_of_weight hp3 hB hH v' hv' w k hsig hL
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
