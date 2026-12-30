import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.SplitTestVector
open Matrix ArtinGalois.UnitaryWeilRepresentation
open scoped Classical

def phiSplit {F : Type} [Field F] (N : ℕ) (μ χ : Fˣ →* ℂˣ) (z : Fˣ) (U : Subgroup (GL (Fin N) F))
    (l : Matrix (Fin N) (Fin N) F) : ℂ :=
  if h : ∃ u ∈ U, l = (z : F) • (u : Matrix (Fin N) (Fin N) F) then
    ((((μ ^ N) * χ) (GeneralLinearGroup.det h.choose) : ℂˣ) : ℂ)⁻¹
  else 0

def actTw {F : Type} [Field F] (N : ℕ) (μ χ : Fˣ →* ℂˣ) (g₁ g₂ : GL (Fin N) F)
    (φ : Matrix (Fin N) (Fin N) F → ℂ) : Matrix (Fin N) (Fin N) F → ℂ :=
  fun l => ((χ (GeneralLinearGroup.det g₁ / GeneralLinearGroup.det g₂) : ℂˣ) : ℂ) * actSplit N μ g₁ g₂ φ l

def LevelFixSplit : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (μ χ : Fˣ →* ℂˣ) (z : Fˣ) (U : Subgroup (GL (Fin N) F)),
    ∀ g₁ ∈ U, ∀ g₂ ∈ U, actTw N μ χ g₁ g₂ (phiSplit N μ χ z U) = phiSplit N μ χ z U

def LevelFixUnr : Prop :=
  ∀ (F : Type) [Field F] (O : Subring F) (N : ℕ) (μ χ : Fˣ →* ℂˣ),
    (∀ u : Fˣ, (u : F) ∈ O → ((u⁻¹ : Fˣ) : F) ∈ O → μ u = 1 ∧ χ u = 1) →
    ∀ g₁ g₂ : GL (Fin N) F, (∀ i j, g₁.1 i j ∈ O ∧ (g₁⁻¹).1 i j ∈ O ∧ g₂.1 i j ∈ O ∧ (g₂⁻¹).1 i j ∈ O) →
      actTw N μ χ g₁ g₂ (fun l => if ∀ i j, l i j ∈ O then 1 else 0) = (fun l => if ∀ i j, l i j ∈ O then 1 else 0)

end ArtinGalois.SplitTestVector
