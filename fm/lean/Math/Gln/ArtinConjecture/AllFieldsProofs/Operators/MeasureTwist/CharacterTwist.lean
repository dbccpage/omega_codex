import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.AllFieldsProofs.Operators.DistributionTwist.Twist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinAllFields.Kron (IsDist)

variable {Z B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z]
  [TotallyDisconnectedSpace Z] [CommRing B] [IsNoetherianRing B] (I : Ideal B) [IsAdicComplete I B]

theorem char_dist {κ : Set Z → B} (hκ : IsDist .univ κ) (ψ : Z →* Bˣ) (hψ : IsCont I fun z => (ψ z : B)) :
    IsDist .univ (fun U => adic I κ fun z => (ψ z : B) * U.indicator 1 z) ∧
    (∀ F : Z → B, IsCont I F → (adic I (fun U => adic I κ fun z => (ψ z : B) * U.indicator 1 z) F) = adic I κ fun z => (ψ z : B) * F z) ∧
    (IsUnitDist κ → IsUnitDist fun U => adic I κ fun z => (ψ z : B) * U.indicator 1 z) :=
  ⟨ArtinAllFieldsProofs.DistributionTwist.dist_tw hκ hψ, fun _ hF => ArtinAllFieldsProofs.DistributionTwist.adic_tw hκ hψ hF, fun h => ArtinAllFieldsProofs.DistributionTwist.unit_tw h ψ hψ⟩

end ArtinAllFieldsProofs.CentralActionTwist
