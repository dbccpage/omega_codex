import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.Statements
import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.PolyhedralFanStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFanR
open Classical Pointwise ArtinGalois.TFan

def DetNorm : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)), OpenCone Ω → ProperOnRays act Ω →
    ∃ (act' : G →* (E ≃L[ℝ] E)) (c : G → ℝ), (∀ γ, 0 < c γ) ∧ (∀ γ (x : E), act' γ x = c γ • act γ x) ∧
      (∀ γ, |LinearMap.det ((act' γ : E ≃L[ℝ] E) : E →ₗ[ℝ] E)| = 1) ∧ ProperOnRays act' Ω

def PFanRaysU : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)), OpenCone Ω → ProperOnRays act Ω →
    (∀ γ, |LinearMap.det ((act γ : E ≃L[ℝ] E) : E →ₗ[ℝ] E)| = 1) →
    ∃ P : Set (Finset E), IsPolyhedralFan Ω P ∧ IsInvariantPolyhedralFan act P

def RaysToOn : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)), ProperOnRays act Ω → ProperOn act Ω

def FanRegularAfterRescaling : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act act' : G →* (E ≃L[ℝ] E)) (c : G → ℝ), (∀ γ, 0 < c γ) → (∀ γ (x : E), act' γ x = c γ • act γ x) →
    OpenCone Ω → ProperOnRays act Ω → ∀ F : Set (List E), IsSimplicialFan Ω F → Inv act' F →
    ∃ F' : Set (List E), IsSimplicialFan Ω F' ∧ Inv act F' ∧ ∀ g' ∈ F', ∃ g ∈ F, coneOf g' = coneOf g

def SFanToPFan : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)) (F : Set (List E)), OpenCone Ω → IsSimplicialFan Ω F → Inv act F →
    ∃ P : Set (Finset E), IsPolyhedralFan Ω P ∧ IsInvariantPolyhedralFan act P

def PFanRaysJ : Prop := DetNorm → PFanRaysU → RaysToOn → BarySub → FanRegularAfterRescaling → SFanToPFan → PFanRays

end ArtinGalois.TFanR
