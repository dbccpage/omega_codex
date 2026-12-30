import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.SenOperatorTwistedVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.L0 (chi toV dZ)
open AbsoluteGrothendieck.TransportRankOne (iA)
open AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SenEigenvalueOfTwistedVectorAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, ClosedSurfaceClasses.IsFreeSenModule p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (m : Fin R → padicIntMvPowerSeries p (d + 1 + e))
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, auxiliaryActionDatum p act U σ m = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (y σ)) • m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∃ a0 : Fin e → ℂ_[p], ∀ i,
      senDerivation₂ p d e c t (iA p (m i)) + T.mulVec (fun r => iA p (m r)) i =
        (1 + (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l)) * iA p (m i)

variable {p} in
theorem r1_eig_atEveryPrime (hT : ClosedSurfaceClasses.UnconditionalSenOperator.SenOperatorOnJetEigenvectorsAtEveryPrime p) : SenEigenvalueOfTwistedVectorAtEveryPrime p := by
  intro hp d e R act c up U T hB H m y a hH h1 h2 t u hL
  obtain ⟨a0, h3⟩ := hT hp d e act c up hB.1 H y a hH h2 t u hL
  let z := MvPowerSeries.map (σ := Fin (d + 1 + e)) (GaussFieldAbelConverse.zc p)
  refine ⟨a0, fun i => ?_⟩
  have h4 : senDerivation₂ p d e c t (z (m i)) + T.mulVec (fun r => z (m r)) i = (MvPowerSeries.C ((1 : ℤ) : ℂ_[p]) +
      ∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l) * z (m i) :=
    MvPowerSeries.ext fun I => h3 R U T hB H (fun r => z (m r)) 1 (multiIndexTotalDegree I) hH (fun σ hσ r J _ => by
      have h5 : semilinearVectorAction₂ p act U σ (fun r => z (m r)) r = z (auxiliaryActionDatum p act U σ m r) := by
        simp only [semilinearVectorAction₂, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, ← jetInertiaActionRingHom_apply, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul,
          Matrix.map_apply, z, actH_map]
      rw [h5, h1 σ hσ, Pi.smul_apply, smul_eq_mul, mul_assoc, map_mul, MvPowerSeries.map_C,
        MvPowerSeries.coeff_C_mul, map_mul, zpow_one]
      rfl) i I le_rfl
  rw [Int.cast_one, map_one, add_assoc (1 : padicComplexPowerSeries p (d + 1 + e))] at h4
  exact h4

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
