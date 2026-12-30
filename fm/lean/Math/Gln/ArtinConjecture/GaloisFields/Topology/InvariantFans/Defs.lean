import Mathlib

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFan
open Classical Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def OpenCone (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ (0 : E) ∉ Ω ∧ (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω) ∧
  ∀ x ∈ closure Ω, -x ∈ closure Ω → x = 0

def coneOf (g : List E) : Set E :=
  {x | ∃ w : Fin g.length → ℝ, (∀ i, 0 ≤ w i) ∧ x = ∑ i, w i • g.get i}

def openConeOf (g : List E) : Set E :=
  {x | ∃ w : Fin g.length → ℝ, (∀ i, 0 < w i) ∧ x = ∑ i, w i • g.get i}

structure IsSimplicialFan (Ω : Set E) (F : Set (List E)) : Prop where
  gens : ∀ g ∈ F, g ≠ [] ∧ LinearIndependent ℝ g.get ∧ ∀ v ∈ g, v ∈ Ω
  face : ∀ g ∈ F, 2 ≤ g.length → ∀ k < g.length, g.eraseIdx k ∈ F
  cover : ∀ x ∈ Ω, ∃! g, g ∈ F ∧ x ∈ openConeOf g
  locfin : ∀ x ∈ Ω, ∃ N ∈ nhds x, {g | g ∈ F ∧ (coneOf g ∩ N).Nonempty}.Finite

variable {G : Type} [Group G]

def ProperOn (act : G →* (E ≃L[ℝ] E)) (Ω : Set E) : Prop :=
  (∀ γ, ∀ x ∈ Ω, act γ x ∈ Ω) ∧ ∀ K ⊆ Ω, IsCompact K → {γ | (act γ '' K ∩ K).Nonempty}.Finite

def PresLattice (act : G →* (E ≃L[ℝ] E)) (L : Submodule ℤ E) : Prop :=
  DiscreteTopology L ∧ Submodule.span ℝ (L : Set E) = ⊤ ∧ ∀ γ, ∀ v ∈ L, act γ v ∈ L

def Inv (act : G →* (E ≃L[ℝ] E)) (F : Set (List E)) : Prop :=
  (∀ γ, ∀ g ∈ F, ∃ g' ∈ F, g'.Perm (g.map (act γ))) ∧
  ∀ γ, ∀ g ∈ F, (g.map (act γ)).Perm g → ∀ v ∈ g, act γ v = v

def FanSubordinate (F : Set (List E)) (𝒱 : Set (Set E)) : Prop := ∀ g ∈ F, ∃ V ∈ 𝒱, coneOf g \ {0} ⊆ V

def AdmCover (act : G →* (E ≃L[ℝ] E)) (Ω : Set E) (𝒱 : Set (Set E)) : Prop :=
  (∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ Ω ∧ ∀ x ∈ V, ∀ t : ℝ, 0 < t → t • x ∈ V) ∧ (∀ γ, ∀ V ∈ 𝒱, (act γ) '' V ∈ 𝒱) ∧
  Ω ⊆ ⋃₀ 𝒱

structure IsPolyhedralFan (Ω : Set E) (P : Set (Finset E)) : Prop where
  sub : ∀ F ∈ P, F.Nonempty ∧ (↑F : Set E) ⊆ Ω ∧ (0 : E) ∉ affineSpan ℝ (↑F : Set E)
  vert : ∀ F ∈ P, ∀ v ∈ F, v ∉ convexHull ℝ (↑(F.erase v) : Set E)
  faces : ∀ F ∈ P, ∀ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ v ∈ F, c ≤ ℓ v) → (∃ v ∈ F, ℓ v = c) → F.filter (fun v => ℓ v = c) ∈ P
  cover : ∀ x ∈ Ω, ∃! F, F ∈ P ∧ ∃ t : ℝ, 0 < t ∧ t • x ∈ intrinsicInterior ℝ (convexHull ℝ (↑F : Set E))
  locfin : ∀ x ∈ Ω, ∃ N ∈ nhds x, {F | F ∈ P ∧ ∃ t : ℝ, 0 < t ∧ (t • (convexHull ℝ (↑F : Set E)) ∩ N).Nonempty}.Finite

def IsInvariantPolyhedralFan (act : G →* (E ≃L[ℝ] E)) (P : Set (Finset E)) : Prop := ∀ γ, ∀ F ∈ P, F.image (act γ) ∈ P

end ArtinGalois.TFan
