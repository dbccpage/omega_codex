import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.OperatorsFromGroupElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SenMatrixSplitting

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def groupElementOperatorsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), isHeisenbergCover₂AtEveryPrime p z k i0 l0 k' M' ψ v π →
    ∃ Cg Cg' : X.F → Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ g ∈ M.V, Cg g * Cg' g = 1 ∧ Cg' g * Cg g = 1 ∧ Matrix.vecMul (deltaRowOnTranslateAtEveryPrime p z π ψ) (Cg g) = deltaRowOnTranslateAtEveryPrime p z π ψ ∧
      (∀ r r', Hol (fun a => z.β (π a)) (Cg g r r') ∧ Hol (fun a => z.β (π a)) (Cg' g r r') ∧
        ∀ n, PowerSeries.coeff n (Cg g r r') ∈ z.G.FF) ∧
      (∀ w, deltaRowOnTranslateAtEveryPrime p z π ψ ⬝ᵥ w = 0 → ThetaConnection (senMatrixOnTranslateAtEveryPrime p z π ψ) ((Cg g).mulVec w) =
        (Cg g).mulVec (ThetaConnection (senMatrixOnTranslateAtEveryPrime p z π ψ) w + (PowerSeries.C (z.β (M.ab g)) * PowerSeries.X) • w))) ∧
    (∀ g ∈ M.V, ∀ g' ∈ M.V, ∃ m, Cg (g * g') = Cg g * Cg g' - Matrix.vecMulVec m (deltaRowOnTranslateAtEveryPrime p z π ψ)) ∧
    ∀ g ∈ M'.V, ∃ m, Cg g = (PowerSeries.C (z.G.io (ψ (M'.ab g))) * es (z.β (M.ab g))) •
      (1 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC)) - Matrix.vecMulVec m (deltaRowOnTranslateAtEveryPrime p z π ψ)
variable {p}

theorem heisenbergCover_beta_neg_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) : z.β (-a) = - z.β a := by
  simp only [PtAtEveryPrime.β, form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
