import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.TriangulationFromFan

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFan
open Classical Pointwise

def ProperOnRays {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type} [Group G]
    (act : G →* (E ≃L[ℝ] E)) (Ω : Set E) : Prop :=
  (∀ γ, ∀ x ∈ Ω, act γ x ∈ Ω) ∧ ∀ K ⊆ Ω, IsCompact K →
    {γ | ∃ x ∈ K, ∃ y ∈ K, ∃ t : ℝ, 0 < t ∧ act γ x = t • y}.Finite

def FanExP : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)), OpenCone Ω → ProperOnRays act Ω → AdmCover act Ω 𝒱 →
    ∃ F : Set (List E), IsSimplicialFan Ω F ∧ Inv act F ∧ FanSubordinate F 𝒱

end ArtinGalois.TFan

namespace ArtinGalois.TSpace

def ZFromFanP : Prop := ArtinGalois.TFan.FanExP → ArtinGalois.TFan.CommonRefine → ZTri2ExistsTC

end ArtinGalois.TSpace
