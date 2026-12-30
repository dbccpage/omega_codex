import Mathlib

open MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg

class LocallyCompactBorelGroup (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] : Prop where
  grp : IsTopologicalGroup G
  lc : LocallyCompactSpace G
  sc : SecondCountableTopology G
  t2 : T2Space G
  borel₂ : BorelSpace G
attribute [instance] LocallyCompactBorelGroup.grp LocallyCompactBorelGroup.lc LocallyCompactBorelGroup.sc LocallyCompactBorelGroup.t2 LocallyCompactBorelGroup.borel₂

section
variable {G G' H Λ Λ' : Type} [Group G] [Group G'] [Group H] [Group Λ] [Group Λ']
def Exact [MeasurableSpace G] (j : Λ →* G) (D : Set G) : Prop := MeasurableSet D ∧ ∀ g, ∃! γ, j γ * g ∈ D
def Disc [TopologicalSpace G] (j : Λ →* G) : Prop := ∀ K, IsCompact K → (j ⁻¹' K).Finite
def ker (j : Λ →* G) (h : G → ℂ) (x y : G) : ℂ := ∑' γ, conj (h (x⁻¹ * j γ * y))
def Kills (ι : H →* G) (B : H →₀ ℂ) (w : G → ℂ) : Prop := ∀ g, (B.sum fun y c => c * w (g * ι y)) = 0
def Like (ι : H →* G) (φ : G → ℂ) (ι' : H →* G') (w : G' → ℂ) : Prop := ∀ B, Kills ι B φ → Kills ι' B w
def Auto [TopologicalSpace G] (j : Λ →* G) (w : G → ℂ) : Prop := Continuous w ∧ (∃ C, ∀ g, ‖w g‖ ≤ C) ∧ ∀ γ g, w (j γ * g) = w g
def Typed (h w : G → ℂ) : Prop := ∀ κ c, (∀ y, h (κ⁻¹ * y) = c * h y) → ∀ g, w (g * κ) = c * w g
def Splits (ι : H →* G) (φ : G → ℂ) (ι' : H →* G') (h : G' → ℂ) : Prop :=
  ∀ y, h y ≠ 0 → ∃ a κ, y = a * ι' κ ∧ (∀ g, φ (g * ι κ) = φ g) ∧ ∀ b, Commute a (ι' b)
def trace [MeasurableSpace G] (j : Λ →* G) (m : Measure G) (D : Set G) (h : G → ℂ) (p : G) : ℂ :=
  ∫ x in D, ∫ g, h g * ker j h x (x * g * p) ∂m ∂m
structure Side [TopologicalSpace G] [MeasurableSpace G] (j : Λ →* G) (m : Measure G) (D : Set G) (h : G → ℂ) : Prop where
  haar : m.IsHaarMeasure ∧ m.IsMulRightInvariant
  exact : Exact j D
  disc : Disc j
  fin : m D ≠ ⊤
  cont : Continuous h ∧ HasCompactSupport h
  bdd : ∃ C : NNReal, ∀ x, eLpNorm (ker j h x) 2 (m.restrict D) ≤ C
def Ell (j : Λ →* G) (ν : G →* G') (G₁ : Subgroup G) (U : Set G') (γ : Λ) : Prop := ν (j γ) ∈ U ∧ ∃ x, x⁻¹ * j γ * x ∈ G₁
structure Match (j : Λ →* G) (j' : Λ' →* G') (ν : G →* G') (G₁ : Subgroup G) (U : Set G') : Prop where
  conjugation₂ : ∀ u ∈ U, ∀ x, x⁻¹ * u * x ∈ U
  rigid : ∀ u ∈ G₁, ν u ∈ U → ∀ g, g⁻¹ * u * g ∈ G₁ → g ∈ G₁
  inj : ∀ γ, ν (j γ) = 1 → γ = 1
  fwd : ∀ γ, Ell j ν G₁ U γ → ∃ δ, IsConj (ν (j γ)) (j' δ)
  bwd : ∀ δ, j' δ ∈ U → ∃ γ, Ell j ν G₁ U γ ∧ IsConj (ν (j γ)) (j' δ)
  one : ∀ γ γ₁, Ell j ν G₁ U γ → Ell j ν G₁ U γ₁ → IsConj (ν (j γ)) (ν (j γ₁)) → IsConj γ γ₁
  one' : ∀ δ δ₁, j' δ ∈ U → IsConj (j' δ) (j' δ₁) → IsConj δ δ₁
  centraliserMatch : ∀ γ δ x, Ell j ν G₁ U γ → x⁻¹ * ν (j γ) * x = j' δ → (∀ c, Commute c γ → ∃ d, x⁻¹ * ν (j c) * x = j' d) ∧
    ∀ d, Commute d δ → ∃ c, x⁻¹ * ν (j c) * x = j' d
structure Over [TopologicalSpace G] [TopologicalSpace G'] (ν : G →* G') (G₁ : Subgroup G) : Prop where
  cont : Continuous ν
  opn : IsOpen (G₁ : Set G)
  onto : ∀ y, ∃ x ∈ G₁, ν x = y
  proper : ∀ K, IsCompact K → IsCompact ((G₁ : Set G) ∩ ν ⁻¹' K)
def lift (ν : G →* G') (G₁ : Subgroup G) (h : G' → ℂ) (x : G) : ℂ := if x ∈ G₁ then h (ν x) else 0
end

def CyclicSubspaceProjection : Prop := ∀ (V V' H X X' : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V'] [TopologicalSpace.SeparableSpace V'] [Group H] [MeasurableSpace X] [MeasurableSpace X']
  (μ : Measure X) (μ' : Measure X') [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (ρ : H →* (V →L[ℂ] V)) (ρ' : H →* (V' →L[ℂ] V'))
  (k l : X → V) (k' l' : X' → V') (C : ℝ) (𝔅 : Set (H →₀ ℂ)) (E : V →L[ℂ] V) (E' : V' →L[ℂ] V'),
  (∀ y, star (ρ y) = ρ y⁻¹ ∧ star (ρ' y) = ρ' y⁻¹) → AEStronglyMeasurable k μ → AEStronglyMeasurable l μ → AEStronglyMeasurable k' μ' →
  AEStronglyMeasurable l' μ' → (∀ x, ‖k x‖ ≤ C ∧ ‖l x‖ ≤ C) → (∀ x, ‖k' x‖ ≤ C ∧ ‖l' x‖ ≤ C) → IsStarProjection E → IsStarProjection E' →
  (∀ w, E w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • ρ y w) = 0) → (∀ w, E' w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • ρ' y w) = 0) →
  (∀ y, ∫ x, ⟪l x, ρ y (k x)⟫_ℂ ∂μ = ∫ x, ⟪l' x, ρ' y (k' x)⟫_ℂ ∂μ') → ∫ x, ⟪l x, E (k x)⟫_ℂ ∂μ = ∫ x, ⟪l' x, E' (k' x)⟫_ℂ ∂μ'

def Two (P : ∀ (G G' Λ Λ' : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G']
    [Group Λ] [Group Λ'], (Λ →* G) → (Λ' →* G') → Measure G → Set G → Prop) : Prop :=
  ∀ (G G' Λ Λ' : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LocallyCompactBorelGroup G']
    [Group Λ] [Group Λ'] [Countable Λ] [Countable Λ'] j j' m D, P G G' Λ Λ' j j' m D

def St_spec : Prop := Two fun G G' _ _ _ _ _ _ _ _ _ _ j j' m D => ∀ (H : Type) [Group H] (ι : H →* G) (ι' : H →* G') m' D' h h' (P : G) (P' : G') (φ : G → ℂ) (ζ : ℂ),
  Side j m D h → Side j' m' D' h' → Splits ι φ ι h → Splits ι φ ι' h' → (∀ y, h (P * y * P⁻¹) = h y) → Auto j φ → (∃ g, ∫ y, h y * φ (g * y) ∂m ≠ 0) →
  ζ ≠ 0 → (∀ w, Auto j w → Typed h w → Like ι φ ι w → ∀ g, w (g * P) = ζ * w g) → (∀ y, trace j m D h (P * ι y) = trace j' m' D' h' (P' * ι' y)) →
  ∃ w ≠ 0, Auto j' w ∧ Typed h' w ∧ Like ι φ ι' w

def St_geo : Prop := Two fun G G' _ _ _ _ _ _ _ _ _ _ j j' m D => ∀ (ν : G →* G') G₁ U D' (f : G' → ℝ≥0∞), m.IsHaarMeasure → Over ν G₁ → Match j j' ν G₁ U →
  Exact j D → Exact j' D' → Measurable f → (∀ y, f y ≠ 0 → y ∈ U) →
  ∫⁻ x in D, ∑' γ, (if x⁻¹ * j γ * x ∈ G₁ then f (ν (x⁻¹ * j γ * x)) else 0) ∂m = ∫⁻ x in D', ∑' δ, f (x⁻¹ * j' δ * x) ∂(m.restrict G₁).map ν

def St_abs : Prop := Two fun G G' _ _ _ _ _ _ _ _ _ _ j j' m D => ∀ (ν : G →* G') G₁ (H : Subgroup G) U (h : G' → ℂ) (P : G) (φ : G → ℂ) (ζ : ℂ),
  Over ν G₁ → Match j j' ν G₁ U → H ≤ G₁ → P ∈ G₁ → (∀ y, Commute (ν P) y) → Side j m D (lift ν G₁ h) → Continuous h → HasCompactSupport h →
  Function.Injective j' → Disc j' → (∃ K, IsCompact K ∧ ∀ x, ∃ δ, j' δ * x ∈ K) →
  (∀ t a, ∀ y ∈ H, h a ≠ 0 → h (t * a * ν (P * y)) ≠ 0 → t ∈ U) → Splits H.subtype φ H.subtype (lift ν G₁ h) → Auto j φ →
  (∃ g, ∫ y, lift ν G₁ h y * φ (g * y) ∂m ≠ 0) → ζ ≠ 0 → (∀ w, Auto j w → Typed (lift ν G₁ h) w → Like H.subtype φ H.subtype w → ∀ g, w (g * P) = ζ * w g) →
  ∃ w ≠ 0, Auto j' w ∧ Typed h w ∧ Like H.subtype φ (ν.comp H.subtype) w

end GeneralLinearForms.JacquetLanglandsSteinberg
