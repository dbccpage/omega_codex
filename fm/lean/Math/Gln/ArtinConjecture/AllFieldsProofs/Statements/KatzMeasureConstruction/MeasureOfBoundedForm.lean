import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def HeadMeasOf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (m : (G → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]),
    (∀ f : G → ℂ_[p], Continuous f → ∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ‖m f‖ ≤ r) →
    (∀ f : G → ℂ_[p], Continuous f → (∀ x, f x ∈ ArtinSoluble.Z.K.Witt p) → m f ∈ ArtinSoluble.Z.K.Witt p) →
    ∃ θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G, ∀ χ : G →* ℂ_[p]ˣ, Cont χ → val θ χ = m (fun g => (χ g : ℂ_[p]))

end ArtinAllFieldsProofs.Z.X
