import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthStatement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FamilyVanishingWithoutRank : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (I : Type) (φ : I → MulAut F) (χ : I → ℤ_[p]) (Q : Dist p F)
    (j : ℕ), (∀ a, Continuous (φ a)) → ProP p F → (∀ a, χ a ∈ U2 p) →
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasCosetGrowthOrder p Q j V ∧
      HasIntegralCharacterTransform p Q V ∧ ∀ a, IsCharacterEquivariant p (φ a) (χ a) Q V ∧ PowerNearlyFixesHoms p (φ a) V) →
    (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ f : LocallyConstant F ℂ_[p], (∀ d, (∀ a, d ∈ EigenclassElements p (φ a)) → f d = 0) → Q f = 0

def ProPresentationAbelianisationHeisenberg : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F), Continuous φ → Pro p φ →
    (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∨ IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ PowerNearlyFixesHoms p φ V

end
end AbsoluteGrothendieck.ScaledProcyclicMoments
