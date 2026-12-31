import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationReductionSpecialization : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ (E : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (x : C.F) (X : C.Dv)
      (γ : C.CurvePlace₂ → C.F) (h : C.F), Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω) →
      DerOn E.toSubfield D → IsDerivationLiftToFunctions C E D δ → x ∈ C.FunctionSubfieldOver E →
      Δ.IsPolarPartOfDerivation E δ (Finsupp.single C.inf x) → (∀ f ∈ C.FunctionSubfieldOver E, f ∈ u → δ f ∈ u) →
      (x = 0 ∨ ∀ V ∈ X.support, rp V ≠ rp C.inf) →
      X ∈ RationallySpannedDivisors C E → IsLocalEquationFamilyOver C E X γ → h ∈ Δ.FormsWithBoundedPoles 0 → h ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      ∃ γ₀ ∈ C.FunctionSubfieldOver E, u.valuation γ₀ = 1 ∧
        (∀ V : C.CurvePlace₂, rp V ∈ X.support.image rp → ∀ τ : C.F, B.IsUnif V τ →
          V.1.valuation γ₀ = V.1.valuation τ ^ (X V)) ∧
        ∃ hm : δ γ₀ / γ₀ * h ∈ u,
          s.SpecializesTo₂ (Δ.av δ x X γ h) (∑ y ∈ X.support.image rp, Δ.rs y (rd ⟨_, hm⟩))

end PadicSections.G.Mv
