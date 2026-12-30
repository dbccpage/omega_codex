import Gln.AnabelianGeometry.Foundations.FreeProPGroup.SubgroupTree

namespace PadicSections
namespace U

def FreeGen.Burnside : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F], IsProP p F →
    ∀ (ι : Type) (x : ι → F), (∀ χ : F →* Multiplicative (ZMod p), IsOpen (χ.ker : Set F) →
      (∀ i, χ (x i) = 1) → ∀ g, χ g = 1) →
    Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F)

theorem FreeGen.presented (hE : FreeStages.TreeDepthOpenSubgroup) (hMF : FreeStages.MagnusFactorsFinitePQuotient)
    (hFa : FreeStages.Factor) (hT : FreeTree.SubgroupTreeOfCharts) (hF : LemD.Free) (hA : FreeTree.Adapt)
    (hB : FreeGen.Burnside) (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F]
    (hP : IsProP p F) (Ch : FreeTree.Charts p F) (x : Bool → F)
    (hx : ∀ χ : F →* Multiplicative (ZMod p), IsOpen (χ.ker : Set F) →
      (∀ i, χ (x i) = 1) → ∀ g, χ g = 1) :
    IsPresented p F x ∅ := by
  have hd := hB p F hP Bool x hx
  have h := FreeTree.presented hE hMF hFa hT hF hA p F hP Ch (FreeGroup.lift x)
    (by rw [← FreeOut.closure_eq]; simpa using hd)
  simpa using h

end U
end PadicSections
