import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.TwistedPureWeightVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TwistedJetStatement

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Js Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem thetaEigenvalueOnSigma_of_twistedJets_atEveryPrime (hO : RestrictionToSigmaRingHom p) (hT : ThetaOnTwistedJetsAtEveryPrime p) : EigenvectorStatementAtEveryPrime p := by
  intro hp d e R act c up U T hB H m k y a hH h1 h2 CC _ _ io t i
  obtain ⟨_, _, _, _, -, hSen⟩ := hB.2
  obtain ⟨th0, u, hL⟩ := hSen.2.2.2.2.1
  obtain ⟨a0, h3⟩ := hT hp d e act c up hB.1 H y a hH h2 th0 u hL
  obtain ⟨⟨j, hj, hjC⟩, -, -, hE⟩ := hO d e c up CC io t
  obtain ⟨j1, j2, j3⟩ := hE act th0 u hB.1 hL
  let z := MvPowerSeries.map (σ := Fin (d + 1 + e)) (GaussFieldAbelConverse.zc p)
  have h4 : senDerivation₂ p d e c th0 (z (m i)) + T.mulVec (fun r => z (m r)) i = (MvPowerSeries.C ((k : ℤ) : ℂ_[p]) +
      ∑ j, MvPowerSeries.C (a j) * th0 j + ∑ l, MvPowerSeries.C (a0 l) * u l) * z (m i) :=
    MvPowerSeries.ext fun I => h3 R U T hB H (fun r => z (m r)) k (multiIndexTotalDegree I) hH (fun σ hσ r J _ => by
      have h5 : semilinearVectorAction₂ p act U σ (fun r => z (m r)) r = z (auxiliaryActionDatum p act U σ m r) := by
        simp only [semilinearVectorAction₂, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, ← jetInertiaActionRingHom_apply, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul,
          Matrix.map_apply, z, actH_map]
      rw [h5, h1 σ hσ, Pi.smul_apply, smul_eq_mul, mul_assoc, map_mul, MvPowerSeries.map_C,
        MvPowerSeries.coeff_C_mul, map_mul, map_pow, zpow_natCast]
      rfl) i I le_rfl
  have h6 := congrArg j h4
  simp only [map_add, map_mul, map_sum, hjC, Matrix.mulVec, dotProduct, Int.cast_natCast, map_natCast] at h6
  simp only [hj, j1, j2, j3, mul_zero, Finset.sum_const_zero, add_zero] at h6
  refine h6.trans ?_
  simp only [map_sum, map_mul, Finset.sum_mul, add_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [onZ, z]; ring

end

end AbsoluteGrothendieck.W71.Ch
