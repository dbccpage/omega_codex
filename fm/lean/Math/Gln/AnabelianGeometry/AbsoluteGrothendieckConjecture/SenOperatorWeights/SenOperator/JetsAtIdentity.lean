import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem constantCoeff_matrixLogSeries (i : Fin h) : constantCoeff (matrixLogSeries₂ N i) = 0 := by
  rw [matrixLogSeries₂, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : constantCoeff (logOneAddX₂ p j) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change logOneAddX₂ p j 0 = 0
    simp [logOneAddX₂]
  rw [map_mul, h0, mul_zero]

theorem jet_Z_eulerDerivation (k : ℕ) (f : padicComplexPowerSeries p h) (hf : mvSeriesVanishesToOrder k f) : mvSeriesVanishesToOrder k (LogarithmicVectorField p N f) := by
  rw [eulerDerivation_eq_sum_Q_pderiv]
  refine mvSeriesVanishesToOrder_sum k _ _ fun i => ?_
  rw [mvSeriesVanishesToOrder_iff_le_order]
  have h1 : (1 : ℕ∞) ≤ ((1 + X i) * matrixLogSeries₂ N i).order := one_le_order_of_constantCoeff_eq_zero₃ (by rw [map_mul, constantCoeff_matrixLogSeries, mul_zero])
  refine le_trans ?_ le_order_mul
  calc ((k + 1 : ℕ) : ℕ∞) = 1 + (k : ℕ∞) := by push_cast; ring
    _ ≤ _ := add_le_add h1 (Z_pderiv k i f hf)

theorem senOperator_preserves_vanishing_order (k : ℕ) (v : Fin R → padicComplexPowerSeries p h) (hv : ∀ r, mvSeriesVanishesToOrder k (v r)) (r : Fin R) :
    mvSeriesVanishesToOrder k (SenOperatorOnVectors p N T v r) := mvSeriesVanishesToOrder_add k _ _ (jet_Z_eulerDerivation k _ (hv r)) (Z_mulVec k T _ hv r)

theorem senOperatorOnVectors_sub (v v' : Fin R → padicComplexPowerSeries p h) : SenOperatorOnVectors p N T (v - v') = SenOperatorOnVectors p N T v - SenOperatorOnVectors p N T v' := by
  funext r
  simp only [SenOperatorOnVectors, Pi.sub_apply, eulerDerivation_sub, Matrix.mulVec_sub]
  ring

theorem coeff_senOperator_jet_at_one (hS : Sen p act N U T) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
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
end AbsoluteGrothendieck.OpenSubgroupModule.Sen
