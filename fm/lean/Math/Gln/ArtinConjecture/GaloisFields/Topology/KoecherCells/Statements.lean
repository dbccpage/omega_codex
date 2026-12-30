import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFanR
open Classical Pointwise ArtinGalois.TFan Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure KoecherHypotheses (Ω S : Set E) : Prop where
  cone : OpenCone Ω
  sub : S ⊆ Ω
  ne : S.Nonempty
  lf : ∀ K : Set E, IsCompact K → (S ∩ K).Finite
  cpos : ∀ s ∈ S, s ∉ convexHull ℝ (S \ {s})
  bd : ∀ ℓ : E →L[ℝ] ℝ, (∀ x ∈ Ω, 0 ≤ ℓ x) → (∃ b ∈ closure Ω, b ≠ 0 ∧ ℓ b = 0) → ∀ c : ℝ, 0 < c → ∃ s ∈ S, ℓ s < c

def CoverC (Ω : Set E) (P : Set (Finset E)) : Prop :=
  ∀ x ∈ Ω, ∃! F, F ∈ P ∧ ∃ t : ℝ, 0 < t ∧ t • x ∈ intrinsicInterior ℝ (convexHull ℝ (↑F : Set E))

def FacesC (P : Set (Finset E)) : Prop :=
  ∀ F ∈ P, ∀ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ v ∈ F, c ≤ ℓ v) → (∃ v ∈ F, ℓ v = c) → F.filter (fun v => ℓ v = c) ∈ P

def KoecherMinimumAttained : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω S : Set E), KoecherHypotheses Ω S →
    ∀ ℓ : E →L[ℝ] ℝ, (∀ x ∈ closure Ω, x ≠ 0 → 0 < ℓ x) →
      (∀ c : ℝ, {s | s ∈ S ∧ ℓ s ≤ c}.Finite) ∧ ∃ s ∈ S, ∀ t ∈ S, ℓ s ≤ ℓ t

def KoecherCellSubsetVertices : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω S : Set E), KoecherHypotheses Ω S →
    ∀ F ∈ argminCells Ω S, (F.Nonempty ∧ (↑F : Set E) ⊆ Ω ∧ (0 : E) ∉ affineSpan ℝ (↑F : Set E)) ∧
      ∀ v ∈ F, v ∉ convexHull ℝ (↑(F.erase v) : Set E)

def KoecherFacesAreCells : Prop :=
  KoecherMinimumAttained → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω S : Set E),
    KoecherHypotheses Ω S → FacesC (argminCells Ω S)

def KoecherCellsMeetRays : Prop :=
  KoecherMinimumAttained → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω S : Set E),
    KoecherHypotheses Ω S → ∀ x ∈ Ω, ∃ F ∈ argminCells Ω S, ∃ t : ℝ, 0 < t ∧ t • x ∈ convexHull ℝ (↑F : Set E)

def KoecherRelativeInteriorFace : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (F : Finset E) (p : E),
    p ∈ convexHull ℝ (↑F : Set E) → ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ v ∈ F, c ≤ ℓ v) ∧ (∃ v ∈ F, ℓ v = c) ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (↑(F.filter (fun v => ℓ v = c)) : Set E))

def KoecherCellUnique : Prop :=
  KoecherMinimumAttained → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω S : Set E),
    KoecherHypotheses Ω S → ∀ x ∈ Ω, ∀ F₁ ∈ argminCells Ω S, ∀ F₂ ∈ argminCells Ω S, ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      t₁ • x ∈ intrinsicInterior ℝ (convexHull ℝ (↑F₁ : Set E)) →
      t₂ • x ∈ intrinsicInterior ℝ (convexHull ℝ (↑F₂ : Set E)) → F₁ = F₂

def KoecherLocallyFinite : Prop :=
  KoecherMinimumAttained → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω S : Set E),
    KoecherHypotheses Ω S → ∀ x ∈ Ω, ∃ N ∈ 𝓝 x,
      {F | F ∈ argminCells Ω S ∧ ∃ t : ℝ, 0 < t ∧ (t • (convexHull ℝ (↑F : Set E)) ∩ N).Nonempty}.Finite

def KoecherJ : Prop := KoecherMinimumAttained → KoecherCellSubsetVertices → KoecherFacesAreCells → KoecherCellsMeetRays → KoecherRelativeInteriorFace → KoecherCellUnique → KoecherLocallyFinite → Koecher

def birkhoffGauge (Ω : Set E) (x y : E) : ℝ := sInf {M : ℝ | 0 < M ∧ M • y - x ∈ closure Ω}

def hd (Ω : Set E) (x y : E) : ℝ := Real.log (birkhoffGauge Ω x y * birkhoffGauge Ω y x)

def ConeDistPseudometric : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E), OpenCone Ω →
    (∀ x ∈ Ω, ∀ y ∈ Ω, hd Ω x y = hd Ω y x ∧ 0 ≤ hd Ω x y) ∧ (∀ x ∈ Ω, hd Ω x x = 0) ∧
    (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, hd Ω x z ≤ hd Ω x y + hd Ω y z) ∧
    ContinuousOn (fun p : E × E => hd Ω p.1 p.2) (Ω ×ˢ Ω)

def ConeDistInvariant : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ω : Set E) (A : E ≃L[ℝ] E),
    (∀ x ∈ Ω, A x ∈ Ω) → (∀ x ∈ Ω, A.symm x ∈ Ω) → ∀ x y : E, hd Ω (A x) (A y) = hd Ω x y

def ConeDistBallCompact : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (f : E → ℝ),
    OpenCone Ω → (∀ x ∈ Ω, 0 < f x) → ContinuousOn f Ω →
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * f x) →
    (∀ x ∈ Ω, ∀ y ∈ closure Ω, f (x + y) ≤ f x) → IsClosed {x | x ∈ Ω ∧ f x ≤ 1} →
    (∀ x, x ∈ Ω → f x = 1 → ∀ R : ℝ, IsCompact {y | y ∈ Ω ∧ f y = 1 ∧ hd Ω x y ≤ R}) ∧
    ∀ x y, x ∈ Ω → f x = 1 → y ∈ Ω → f y = 1 → ∀ R : ℝ, hd Ω x y ≤ R → Real.exp R • x - y ∈ closure Ω

def NetAbs : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Z : Set E) (d : E → E → ℝ) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)), Z.Nonempty → IsClosed Z → (∀ γ, (act γ : E → E) '' Z = Z) →
    (∀ x ∈ Z, ∀ y ∈ Z, d x y = d y x ∧ 0 ≤ d x y) → (∀ x ∈ Z, d x x = 0) →
    (∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, d x z ≤ d x y + d y z) → ContinuousOn (fun p : E × E => d p.1 p.2) (Z ×ˢ Z) →
    (∀ γ, ∀ x ∈ Z, ∀ y ∈ Z, d (act γ x) (act γ y) = d x y) →
    (∀ x ∈ Z, ∀ R : ℝ, IsCompact {y | y ∈ Z ∧ d x y ≤ R}) →
    (∀ K ⊆ Z, IsCompact K → {γ | ((act γ : E → E) '' K ∩ K).Nonempty}.Finite) →
    ∃ S ⊆ Z, S.Nonempty ∧ (∀ γ, (act γ : E → E) '' S = S) ∧ (∀ K : Set E, IsCompact K → (S ∩ K).Finite) ∧
      ∀ x ∈ Z, ∃ s ∈ S, d x s ≤ 2

def NetExJ : Prop := ConeDistPseudometric → ConeDistInvariant → ConeDistBallCompact → NetAbs → RaysToOn → NetEx

end ArtinGalois.TFanR
