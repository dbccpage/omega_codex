import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.SymmetryMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem boundary_foxDerivative_eq_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hD : DataAtEveryPrime p M act c up U) : ∀ v ∈ M.V, dZ p (delAtEveryPrime p M) (M.D v) = th p (M.ab v) - 1 := by
  obtain ⟨hP, hF, -⟩ := hD
  have hb : IsFreeProPBasis p M.V M.R M.b := M.ex.2.1
  have hab := hP.2.2.1
  intro v hv
  have key := crossedMap_ext_of_basis (p := p) (h := M.h) hb (a := fun v : M.V => M.ab (v : X.F))
    (fun v w => abelianCoords_mul hab v.2 w.2) (isLocallyConstant_toZModPow_of_isHom₂ hab)
    (E1 := fun v : M.V => dZ p (delAtEveryPrime p M) (M.D (v : X.F))) (E2 := fun v : M.V => th p (M.ab (v : X.F)) - 1)
    (fun v w => by
      show dZ p (delAtEveryPrime p M) (M.D ((v : X.F) * w)) = _
      rw [hF.1 v v.2 w w.2, dZ_add_smul₂])
    (fun v w => by
      show th p (M.ab ((v : X.F) * w)) - 1 = _
      rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add]; ring)
    (fun k => by
      have e : (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (dZ p (delAtEveryPrime p M) (M.D (v : X.F)))) =
          fun v : M.V => ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) *
            Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (th p (delAtEveryPrime p M r) - 1) := by
        funext v; simp only [dZ, map_sum, map_mul]
      rw [e]
      exact (isLocallyConstant_pi_fin (f := fun v : M.V => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r))
        fun r => hF.2.2.2.1 k r).comp fun g => ∑ r, g r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (th p (delAtEveryPrime p M r) - 1))
    (fun k => by
      simp only [map_sub, map_one]
      exact (isLocallyConstant_mk_binomialMonomial hab k).sub (IsLocallyConstant.const _))
    (fun r => by
      show dZ p (delAtEveryPrime p M) (M.D ((M.b r : M.V) : X.F)) = th p (M.ab ((M.b r : M.V) : X.F)) - 1
      rw [hF.2.1 r, fin_castAdd_zero_eq₂, dZ_single_one]; rfl)
    ⟨v, hv⟩
  exact key

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem foxDerivative_basis_eq_single_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hD : DataAtEveryPrime p M act c up U) (r : Fin M.R) : M.D (M.b r : X.F) = Pi.single r 1 := by
  rw [hD.2.1.2.1 r, fin_castAdd_zero_eq₂]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra

end
