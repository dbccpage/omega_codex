import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def FormMapAdditive : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X X' : C.Dv) (A A' : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsPointFieldDegreeZeroDivisor k C P X' → IsForwardDifferentialMap k Δ Δ' P X A → IsForwardDifferentialMap k Δ Δ' P X' A' →
    IsForwardDifferentialMap k Δ Δ' P (X + X') (A + A') ∧ (C.fl X ≤ k0 K k Ω → A = 0)

end PadicSections.G.Mv
