import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SpecialDivisorStatements.NoUniversallySpecialPlace : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ d : ℕ, d + 1 ≤ C.g → ∀ a : C.CurvePlace₂,
    ¬ ∀ E : C.Dv, 0 ≤ E → E.deg = (d : ℤ) → 2 ≤ C.ℓ (E + C.pnt a)

def SpecialDivisorStatements.GenericPointUniqueDifference : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → 2 ≤ C.g →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L → ∀ P V : C.CurvePlace₂, C.IsGenericPointOver L P →
    C.fl (C.pnt V - C.pnt P) ≤ L → V = P

def SpecialDivisorStatements.DivisorFieldOfNonzeroMultiple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C.g →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ X ∈ B.DegreeZeroDivisors Ω C.F, ∀ N : ℤ, N ≠ 0 →
    C.fl (N • X) ≤ L → C.fl X ≤ L

end PadicSections.G.Mv
