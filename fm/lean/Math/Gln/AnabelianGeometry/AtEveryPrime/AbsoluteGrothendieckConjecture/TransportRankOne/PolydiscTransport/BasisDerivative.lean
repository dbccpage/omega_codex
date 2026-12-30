import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.BasisDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem transportMatrix_unique_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1)
    (Ψ Ψ' : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h))
    (hΨ : ∀ v ∈ M.V, Ψ.mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) =
      Ψ'.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r))
    (hF : ∀ r : Fin M.R, M.D (M.b r : X.F) = Pi.single r 1) : Ψ = Ψ' := by
  refine Matrix.ext fun i r => ?_
  have := congrFun (hΨ _ (M.b r).2) i
  rw [hF r, psh_single, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  exact this

theorem foxDerivation_basis_eq_single₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hD : DataAtEveryPrime p M act c up U) (r : Fin M.R) : M.D (M.b r : X.F) = Pi.single r 1 := by
  rw [hD.2.1.2.1 r, fin_castAdd_zero_eq₂]
