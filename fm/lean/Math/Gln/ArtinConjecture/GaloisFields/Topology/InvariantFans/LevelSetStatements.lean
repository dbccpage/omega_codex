import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.RayReductionStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFanR
open Classical Pointwise ArtinGalois.TFan Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure KoszulVinbergProperties (Ω : Set E) (f : E → ℝ) : Prop where
  pos : ∀ x ∈ Ω, 0 < f x
  cont : ContinuousOn f Ω
  hom : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * f x
  det : ∀ A : E ≃L[ℝ] E, (∀ x ∈ Ω, A x ∈ Ω) → (∀ x ∈ Ω, A.symm x ∈ Ω) →
    ∀ x ∈ Ω, f (A x) = |LinearMap.det ((A : E ≃L[ℝ] E) : E →ₗ[ℝ] E)|⁻¹ * f x
  sconv : StrictConvexOn ℝ Ω f
  anti : ∀ x ∈ Ω, ∀ y ∈ closure Ω, f (x + y) ≤ f x
  decay : ∀ x ∈ Ω, ∀ b ∈ closure Ω, b ≠ 0 → Tendsto (fun t : ℝ => f (x + t • b)) atTop (𝓝 0)
  closed : IsClosed {x | x ∈ Ω ∧ f x ≤ 1}

def ExistsKoszulVinberg : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E),
    OpenCone Ω → ∃ f : E → ℝ, KoszulVinbergProperties Ω f

def BdApproach : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (f : E → ℝ),
    OpenCone Ω → KoszulVinbergProperties Ω f → ∀ ℓ : E →L[ℝ] ℝ, (∀ x ∈ Ω, 0 ≤ ℓ x) → (∃ b ∈ closure Ω, b ≠ 0 ∧ ℓ b = 0) →
    ∀ c : ℝ, 0 < c → ∃ y ∈ Ω, f y = 1 ∧ ℓ y < c

def NetEx : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)) (f : E → ℝ), OpenCone Ω → ProperOnRays act Ω →
    (∀ x ∈ Ω, 0 < f x) → ContinuousOn f Ω →
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * f x) →
    (∀ x ∈ Ω, ∀ y ∈ closure Ω, f (x + y) ≤ f x) → (∀ γ, ∀ x ∈ Ω, f (act γ x) = f x) →
    IsClosed {x | x ∈ Ω ∧ f x ≤ 1} →
    ∃ S : Set E, S ⊆ {x | x ∈ Ω ∧ f x = 1} ∧ S.Nonempty ∧ (∀ γ, (act γ : E → E) '' S = S) ∧
      (∀ K : Set E, IsCompact K → (S ∩ K).Finite) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ω, f x = 1 → ∃ s ∈ S, R • x - s ∈ closure Ω

def ConvPos : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ω : Set E) (f : E → ℝ), Convex ℝ Ω →
    StrictConvexOn ℝ Ω f → ∀ S ⊆ {x | x ∈ Ω ∧ f x = 1}, ∀ s ∈ S, s ∉ convexHull ℝ (S \ {s})

def argminCells (Ω S : Set E) : Set (Finset E) :=
  {F | F.Nonempty ∧ ∃ ℓ : E →L[ℝ] ℝ, (∀ x ∈ closure Ω, x ≠ 0 → 0 < ℓ x) ∧
    (↑F : Set E) = {s | s ∈ S ∧ ∀ t ∈ S, ℓ s ≤ ℓ t}}

def Koecher : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω S : Set E),
    OpenCone Ω → S ⊆ Ω → S.Nonempty → (∀ K : Set E, IsCompact K → (S ∩ K).Finite) →
    (∀ s ∈ S, s ∉ convexHull ℝ (S \ {s})) →
    (∀ ℓ : E →L[ℝ] ℝ, (∀ x ∈ Ω, 0 ≤ ℓ x) → (∃ b ∈ closure Ω, b ≠ 0 ∧ ℓ b = 0) → ∀ c : ℝ, 0 < c → ∃ s ∈ S, ℓ s < c) →
    IsPolyhedralFan Ω (argminCells Ω S)

def CellsInv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ω S : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)), (∀ γ, ∀ x ∈ Ω, act γ x ∈ Ω) → (∀ γ, (act γ : E → E) '' S = S) →
    IsInvariantPolyhedralFan act (argminCells Ω S)

def UnimodularFanRaysOfKoecher : Prop := ExistsKoszulVinberg → BdApproach → NetEx → ConvPos → Koecher → CellsInv → PFanRaysU

end ArtinGalois.TFanR
