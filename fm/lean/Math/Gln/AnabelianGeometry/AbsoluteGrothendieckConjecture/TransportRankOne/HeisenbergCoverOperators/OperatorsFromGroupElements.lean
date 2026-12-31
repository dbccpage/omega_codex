import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapProducts

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def groupElementOperatorsExist : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : Mod X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), isHeisenbergCover₂ p z k i0 l0 k' M' ψ v π →
    ∃ Cg Cg' : X.F → Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ g ∈ M.V, Cg g * Cg' g = 1 ∧ Cg' g * Cg g = 1 ∧ Matrix.vecMul (deltaRowOnTranslate p z π ψ) (Cg g) = deltaRowOnTranslate p z π ψ ∧
      (∀ r r', Hol (fun a => z.β (π a)) (Cg g r r') ∧ Hol (fun a => z.β (π a)) (Cg' g r r') ∧
        ∀ n, PowerSeries.coeff n (Cg g r r') ∈ z.G.FF) ∧
      (∀ w, deltaRowOnTranslate p z π ψ ⬝ᵥ w = 0 → ThetaConnection (senMatrixOnTranslate p z π ψ) ((Cg g).mulVec w) =
        (Cg g).mulVec (ThetaConnection (senMatrixOnTranslate p z π ψ) w + (PowerSeries.C (z.β (M.ab g)) * PowerSeries.X) • w))) ∧
    (∀ g ∈ M.V, ∀ g' ∈ M.V, ∃ m, Cg (g * g') = Cg g * Cg g' - Matrix.vecMulVec m (deltaRowOnTranslate p z π ψ)) ∧
    ∀ g ∈ M'.V, ∃ m, Cg g = (PowerSeries.C (z.G.io (ψ (M'.ab g))) * es (z.β (M.ab g))) •
      (1 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC)) - Matrix.vecMulVec m (deltaRowOnTranslate p z π ψ)

variable {p}

theorem vecMulVec_sub_left {A : Type} [CommRing A] {R : ℕ} (m m' δ : Fin R → A) :
    Matrix.vecMulVec (m - m') δ = Matrix.vecMulVec m δ - Matrix.vecMulVec m' δ := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.sub_apply, sub_mul]

theorem vecMulVec_zero_left {A : Type} [CommRing A] {R : ℕ} (δ : Fin R → A) :
    Matrix.vecMulVec (0 : Fin R → A) δ = 0 := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul, Matrix.zero_apply]

theorem heisenbergCover_beta_neg {X : Ctx p} {M : Mod X} (z : Pt M) (a : M.B) : z.β (-a) = - z.β a := by
  simp only [Pt.β, form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
