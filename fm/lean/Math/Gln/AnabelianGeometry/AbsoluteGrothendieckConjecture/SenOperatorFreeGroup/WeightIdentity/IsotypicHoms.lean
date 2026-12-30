import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements

namespace AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def idW {F : Type} [Group F] [TopologicalSpace F] (V N : Subgroup F)
    (ψ : LocallyConstant F ℂ_[p]) (φ : ContinuousPadicComplexHoms p N) : Prop :=
  ∀ v ∈ V, ∀ x y : N, (y : F) = v * x * v⁻¹ → ψ v * (φ : N → ℂ_[p]) y = (φ : N → ℂ_[p]) x

end
end AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
