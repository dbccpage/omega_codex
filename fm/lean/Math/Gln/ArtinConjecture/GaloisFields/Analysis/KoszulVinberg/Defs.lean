import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFanR
open Classical Pointwise ArtinGalois.TFan Filter Topology MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def openDualCone (Ω : Set E) : Set E := {ξ | ∀ x ∈ closure Ω, x ≠ 0 → 0 < inner ℝ (ξ) (x)}

def coord (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (stdOrthonormalBasis ℝ E).repr

def kv (Ω : Set E) (x : E) : ℝ :=
  ∫ y in (coord E).symm ⁻¹' openDualCone Ω, Real.exp (-inner ℝ ((coord E).symm y) (x))

def DualOpen : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    IsOpen (openDualCone Ω) ∧ (openDualCone Ω).Nonempty ∧ Convex ℝ (openDualCone Ω) ∧ (∀ ξ ∈ openDualCone Ω, ∀ t : ℝ, 0 < t → t • ξ ∈ openDualCone Ω) ∧
    ∀ x ∈ Ω, ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ y ∈ U, ∀ ξ ∈ closure (openDualCone Ω), δ * ‖ξ‖ ≤ inner ℝ (ξ) (y)

def KoszulVinbergIntegrable : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    ∀ x ∈ Ω, IntegrableOn (fun y => Real.exp (-inner ℝ ((coord E).symm y) (x))) ((coord E).symm ⁻¹' openDualCone Ω) ∧ 0 < kv Ω x

def KoszulVinbergContinuous : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    ContinuousOn (kv Ω) Ω

def KoszulVinbergHomogeneous : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → kv Ω (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * kv Ω x

def KoszulVinbergDetEquivariance : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    ∀ A : E ≃L[ℝ] E, (∀ x ∈ Ω, A x ∈ Ω) → (∀ x ∈ Ω, A.symm x ∈ Ω) →
      ∀ x ∈ Ω, kv Ω (A x) = |LinearMap.det ((A : E ≃L[ℝ] E) : E →ₗ[ℝ] E)|⁻¹ * kv Ω x

def KoszulVinbergStrictConvex : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    StrictConvexOn ℝ Ω (kv Ω)

def KoszulVinbergAntitone : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    ∀ x ∈ Ω, ∀ y ∈ closure Ω, kv Ω (x + y) ≤ kv Ω x

def KoszulVinbergTendstoZero : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    ∀ x ∈ Ω, ∀ b ∈ closure Ω, b ≠ 0 → Tendsto (fun t : ℝ => kv Ω (x + t • b)) atTop (𝓝 0)

def KoszulVinbergSublevelClosed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    IsClosed {x | x ∈ Ω ∧ kv Ω x ≤ 1}

def ExistsKoszulVinbergOfProperties : Prop := DualOpen → KoszulVinbergIntegrable → KoszulVinbergContinuous → KoszulVinbergHomogeneous → KoszulVinbergDetEquivariance → KoszulVinbergStrictConvex → KoszulVinbergAntitone → KoszulVinbergTendstoZero → KoszulVinbergSublevelClosed → ExistsKoszulVinberg

end ArtinGalois.TFanR
