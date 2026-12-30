import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo Matrix

noncomputable section

def fixedDegreeTwoThreeEquations {K : Type} [CommRing K] {h : ℕ} (P ω : Matrix (Fin h) (Fin h) K)
    (D c : Fin h → Fin h → Fin h → K) : Prop :=
  P * ω + ω * Pᵀ = ω ∧ ∀ i l m,
    ∑ j, P i j * c j l m + ∑ j, P l j * c i j m + ∑ j, P m j * c i l j +
      ∑ j, D i l j * ω j m + ∑ k, ω i k * D l m k = c i l m

variable (p : ℕ) [Fact p.Prime]

def relatorDegreeTwoThreeEquations : Prop :=
  magnusActionIsRep p → continuousRepHasDerivative p →
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ →
    ∃ (ω : Matrix (Fin (g * 2)) (Fin (g * 2)) ℂ_[p]) (c : Fin (g * 2) → Fin (g * 2) → Fin (g * 2) → ℂ_[p]),
      IsUnit ω.det ∧ fixedDegreeTwoThreeEquations (lengthOneBlock p Θ) ω (fun i l j => Θ (wordOfPair i l) (wordOfLetter j)) c

def kernelBlockZeroOfEquations : Prop :=
  ∀ (h : ℕ) (Θ : nonemptyWordLe h 2 → nonemptyWordLe h 2 → ℂ_[p]),
    (∀ y : Fin h → ℂ_[p], Matrix.vecMul y (lengthOneBlock p Θ) = 0 →
      lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0) →
    ∀ (ω : Matrix (Fin h) (Fin h) ℂ_[p]) (c : Fin h → Fin h → Fin h → ℂ_[p]), IsUnit ω.det →
      fixedDegreeTwoThreeEquations (lengthOneBlock p Θ) ω (fun i l j => Θ (wordOfPair i l) (wordOfLetter j)) c →
    ∀ y y' u : Fin h → ℂ_[p],
      Matrix.vecMul y (lengthOneBlock p Θ) = 0 → Matrix.vecMul y' (lengthOneBlock p Θ) = 0 →
      (lengthOneBlock p Θ).mulVec u = 0 →
        ∑ i, ∑ l, ∑ j, y i * y' l * Θ (wordOfPair i l) (wordOfLetter j) * u j = 0

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
