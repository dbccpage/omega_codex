import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def GnB : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok → B.IsGenus k Fk M.C.g

def NHb : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok → NHk k Fk → IsNonHyperellipticGenusGeThree M.C

def MoB : Prop :=
  ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (Fk : Type) [Field Fk] [Algebra k Fk]
    (M : CurveModelData k Ω Fk), M.ok → (IsNonIsotrivial k Fk ↔ MoC M.C)

def FrobeniusTwistComposition₂ : Prop :=
  (∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
    ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel →
    ∀ (Fk Fk₁ : Type) [Field Fk] [Field Fk₁] [Algebra k Fk] [Algebra k Fk₁],
      B.IsFunField k Fk → B.IsFunField k Fk₁ →
    ∀ (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂) (j₁ : Fk₁ →+* C₁.F) (e₁ : B.HPlace k Fk₁ → C₁.CurvePlace₂),
      ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) C.g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ (k0 k k Ω) C₁.g j₁ e₁ →
    ∀ (ε : Fk ≃+* Fk₁) (a : Fk →ₐ[k] Fk₁), (∀ x : Fk, a x = ε (x ^ p)) →
    ∀ J : C.F →ₐ[Ω] C₁.F, (J : C.F →+* C₁.F).comp j = j₁.comp (a : Fk →+* Fk₁) → IsFrobeniusTwistMap k p 1 C C₁ J) ∧
  (∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
    ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel →
    ∀ (Fk : Type) [Field Fk] [Algebra k Fk], B.IsFunField k Fk →
    ∀ (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂) (j₁ : Fk →+* C₁.F) (e₁ : B.HPlace k Fk → C₁.CurvePlace₂),
      ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) C.g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ (k0 k k Ω) C₁.g j₁ e₁ →
    ∀ J : C.F →ₐ[Ω] C₁.F, (J : C.F →+* C₁.F).comp j = j₁ → IsFrobeniusTwistMap k p 0 C C₁ J) ∧
  (∀ (p i i' : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (C C₁ C₂ : Cv k Ω)
    (J : C.F →ₐ[Ω] C₁.F) (J' : C₁.F →ₐ[Ω] C₂.F),
    IsFrobeniusTwistMap k p i C C₁ J → IsFrobeniusTwistMap k p i' C₁ C₂ J' → IsFrobeniusTwistMap k p (i + i') C C₂ (J'.comp J))

def KodairaSpencerUniqueness : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsFormOver₂ C L F₁ →
  ∀ (D : Ω → Ω) (ks : C.F → Ω), DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks →
    (∃ q ∈ B.LSp (2 • Δ.K₀), ks q ≠ 0) → IsNonzeroBicanonicalFunctional k Δ ks

def MdE : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk], B.IsFunField k Fk →
  ∀ g : ℕ, B.IsGenus k Fk g → 1 ≤ g → ∃ M : CurveModelData k Ω Fk, M.ok

end PadicSections.G.Mv
