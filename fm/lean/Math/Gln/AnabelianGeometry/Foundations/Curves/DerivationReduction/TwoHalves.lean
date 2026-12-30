import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RegularLiftValueMem : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ (E : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F)
      (h : C.F), k0 K k Ω ≤ E → DerOn E.toSubfield D → IsDerivationLiftToFunctions C E D δ →
      Δ.IsPolarPartOfDerivation E δ (Finsupp.single C.inf 0) → (∀ f ∈ C.FunctionSubfieldOver E, f ∈ u → δ f ∈ u) →
      X ∈ RationallySpannedDivisors C E → IsLocalEquationFamilyOver C E X γ → h ∈ Δ.FormsWithBoundedPoles 0 → h ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      Δ.av δ 0 X γ h ∈ s.w

def IntegralGenericValues : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ P U : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P → ∀ a ∈ C'.ptF (k0 K k Ω) P,
    (∀ (s : Sp Ω) (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' → rp' P = U → a ∈ s.w) →
    ∃ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ U.1 ∧ C'.vl P f = a

theorem ar_of_averageOfRegularLift_integralGenericValues (ha : RegularLiftValueMem) (hb : IntegralGenericValues) : DerivationReductionStep := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU
  exact ⟨ha p K k Ω hp hU, hb p K k Ω hp hU⟩

end PadicSections.G.Mv
