import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ResidueTheoremForms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ h : C.F, ∑ᶠ V, Δ.rs V h = 0

def CanonicalDivisorDegreeDimension : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  B.HDiv.deg Δ.K₀ = 2 * (C.g : ℤ) - 2 ∧ C.ℓ Δ.K₀ = C.g

def RepartitionFormDuality : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ D : C.Dv, ∀ ξ : C.CurvePlace₂ →₀ C.F, (∃ f, IsCongruentModAdeles C D ξ f) ↔ ∀ h ∈ Δ.FormsWithBoundedPoles (-D), Δ.pr ξ h = 0

def FunctionalIsLocalResidue : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ D : C.Dv, ∀ (φ : Δ.FormsWithBoundedPoles (-D) →ₗ[Ω] Ω) (V : C.CurvePlace₂), ∃ x : C.F, ∀ h : Δ.FormsWithBoundedPoles (-D), φ h = Δ.rs V (x * h)

theorem residueStatement_of_duality (hA : ResidueTheoremForms) (hB : CanonicalDivisorDegreeDimension) (hC : RepartitionFormDuality) (hD : FunctionalIsLocalResidue) : ResidueStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 Δ
  exact ⟨hA p K k Ω hp hU C hC0 Δ, (hB p K k Ω hp hU C hC0 Δ).1, (hB p K k Ω hp hU C hC0 Δ).2,
    fun D => ⟨hC p K k Ω hp hU C hC0 Δ D, hD p K k Ω hp hU C hC0 Δ D⟩⟩

end PadicSections.G.Mv
