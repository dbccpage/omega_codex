import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LinearDescentOfScalar : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (U : Submodule Ω C.F) (n : ℕ) (w r : Fin n → C.F) (ν₀ : Fin n)
    (v : C.F), C.IsSpannedOverSubfield L U → (∀ ν, w ν ∈ C.FunctionSubfieldOver L) → (∀ ν, r ν ∈ C.FunctionSubfieldOver L) → r ν₀ ≠ 0 →
    (∀ ν, w ν - v * r ν ∈ U) → ∃ v' ∈ C.FunctionSubfieldOver L, ∀ ν, w ν - v' * r ν ∈ U

end PadicSections.G.Mv
