import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.KernelAndRootSpanning

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def KernelSpannedOverSubfield : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (E : IntermediateField K Ω) (U : Submodule Ω C.F) (φ : C.F →ₗ[Ω] C.F),
    C.IsSpannedOverSubfield E U → (∀ x ∈ C.FunctionSubfieldOver E, φ x ∈ C.FunctionSubfieldOver E) → C.IsSpannedOverSubfield E (U ⊓ LinearMap.ker φ)

def LogDerivSolutionsArePthPowerMultiples : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  (∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p) →
  ∀ (g' : C.F) (Y Y' : C.Dv) (N : ℤ), B.IsDivOf Ω C.F g' (p • Y' - Y) → g' ≠ 0 →
  ∀ h : C.F, (h ∈ B.LSp (Y + C.nInf (p * N)) ∧ Δ.dr h = Δ.dl g' * h) ↔
    ∃ e ∈ B.LSp (Y' + C.nInf N), h = g' * e ^ p

def PthRootSpanRiemannRoch : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (E L' : IntermediateField K Ω), (∀ a : Ω, a ∈ L' ↔ a ^ p ∈ E) →
  ∀ u ∈ B.LSp (C.nInf (3 * C.g)), u ^ p ∈ C.FunctionSubfieldOver E → u ∈ C.RationalRiemannRochSpan L'

end PadicSections.G.KernelAndRootSpanning
