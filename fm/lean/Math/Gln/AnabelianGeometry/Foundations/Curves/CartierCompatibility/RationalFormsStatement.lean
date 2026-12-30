import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.FormsStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CartierCommutesOnRationalForms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A →
    ∀ h h' : Δ.FormsWithBoundedPoles 0, (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) → (h' : C.F) = Δ.CartierOperator p h →
      ((A h' : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.CartierOperator p (A h)

def CartierCommutationReduction : Prop := CartierCommutesOnRationalForms → FormMapCommutesWithCartier

theorem formMapCommutesWithCartier_of_rationalForms (hr : CartierCommutationReduction) (h1 : CartierCommutesOnRationalForms) : FormMapCommutesWithCartier := hr h1

end PadicSections.G.Mv
