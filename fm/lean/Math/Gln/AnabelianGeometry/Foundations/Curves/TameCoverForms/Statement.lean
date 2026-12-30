import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def TameCoverKodairaSpencerZero : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C₂ C₁ : Cv k Ω, C₂.IsCurveModel → C₁.IsCurveModel → ∀ (G : Type) [CommGroup G] [Fintype G], ¬ p ∣ Fintype.card G →
  ∀ (j : C₂.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C₂ C₁ j ρ →
  ∀ (Δ₂ : CoordinateDerivation₂ C₂) (Δ₁ : CoordinateDerivation₂ C₁), Δ₁.t₀ = j Δ₂.t₀ →
  ∀ (L : Subfield k) (F₂ : Subfield C₂.F), SL p L → IsFormOver₂ C₂ L F₂ →
    (∀ D : Ω → Ω, DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ₂ L F₂ D 0) →
  ∃ F₃ : Subfield C₁.F, IsFormOver₂ C₁ L F₃ ∧ ∀ (D : Ω → Ω) (ks₁ : C₁.F → Ω), DerOn (iO L) D →
    IsKodairaSpencerMapAlongForm Δ₁ L F₃ D ks₁ → ∀ q ∈ B.LSp (2 • Δ₁.K₀), ks₁ q = 0

def RaX : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C' : Cv k Ω, C.IsCurveModel → C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 k k Ω) P →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
  ∀ X : C.Dv, Cor k C P ρ ρ' ε X →
    ∃ X'' : C.Dv, X'' - X ∈ B.Prin Ω C.F ∧ IsPointFieldDegreeZeroDivisor k C P X'' ∧ Cor k C P ρ ρ' ε X''

def GenericPlaceOverFrobeniusTwist : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), IsFrobeniusTwistMap k p i C C₁ j →
  ∀ (P : C.CurvePlace₂) (P₁ : C₁.CurvePlace₂), C.IsGenericPointOver (k0 k k Ω) P → und j P₁ = P → C₁.IsGenericPointOver (k0 k k Ω) P₁

end PadicSections.G.Mv
