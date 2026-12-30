import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ID_Cut_atEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), 1 ≤ j → IsMomentDistribution p ρ j Q →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ χ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V χ →
    ∀ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ' →
    (∀ v : V, ψ' v = (((χ v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) →
    ∀ (e : ℕ) (ks : Fin e → ℤ), HasCohomologyWeights p ρ V χ e ks →
    (V.index : ℂ_[p]) * Q ψ' = ∑ i, ((ks i : ℤ) : ℂ_[p]) ^ j

end

end AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
