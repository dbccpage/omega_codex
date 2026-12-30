import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeBasisStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def foxColumnMatrix₂AtEveryPrime {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) {m : ℕ}
    (Ψ2 : Matrix (Fin M.R) (Fin m) (PowerSeries z.G.CC)) :
    Matrix (Fin M.R) (Fin M'.R ⊕ Fin m) (PowerSeries z.G.CC) :=
  fun r t => Sum.elim (fun l => onZ z.G.io z.β (M.D (M'.b l : X.F) r)) (fun j => Ψ2 r j) t

def FoxBasisSublatticeAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    ∃ (m n : ℕ) (q : Fin m → Fin M.h → ℤ_[p]) (ξ : Fin n → Fin M.h → ℤ_[p])
      (Ψ2 : Matrix (Fin M.R) (Fin m) (PowerSeries z.G.CC))
      (Θ : Matrix (Fin M'.R ⊕ Fin m) (Fin n × Fin M.R) (PowerSeries z.G.CC))
      (Θ' : Matrix (Fin n × Fin M.R) (Fin M'.R ⊕ Fin m) (PowerSeries z.G.CC)),
      (∀ j, ¬ Cong k (q j) 0) ∧ (∀ j j', Cong k (q j) (q j') → j = j') ∧
      (∀ a, ∃ i, Cong k a (ξ i)) ∧ (∀ i i', Cong k (ξ i) (ξ i') → i = i') ∧
      (∀ r j, Hol z.β (Ψ2 r j)) ∧
      (∀ t u, Hol (fun a => z.β (π a)) (Θ t u) ∧ Hol (fun a => z.β (π a)) (Θ' u t)) ∧
      (∀ (r : Fin M.R) (u : Fin n × Fin M.R), (foxColumnMatrix₂AtEveryPrime p M M' z Ψ2 * Θ) r u =
        if r = u.2 then es (z.β (ξ u.1)) else 0) ∧ Θ * Θ' = 1 ∧
      ∀ j, dd z.β (fun r => M.ab (M.b r)) (fun r => Ψ2 r j) = es (z.β (q j)) - 1

def FoxBasisSublatticeOfInputsAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → ClassesOfPointAtEveryPrime p → FoxBasisSublatticeAtEveryPrime p

end

end AbsoluteGrothendieck.W72.Fox
