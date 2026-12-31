import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.ValuesOfPowers

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LiftKillsRationalFunctions : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F), k0 K k Ω ≤ L → IsDerivationLiftToFunctions C L D δ →
    δ Δ.t₀ = 0 → ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), δ f = 0

def LiftIteratePEqZero : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F), DerOn L.toSubfield D →
    IsDerivationLiftToFunctions C L D δ → δ Δ.t₀ = 0 → (∀ a ∈ L, D^[p] a = 0) → ∀ f ∈ C.FunctionSubfieldOver L, δ^[p] f = 0

def LocalTermCartierRelation : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F)
    (h : C.F), k0 K k Ω ≤ L → DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → δ Δ.t₀ = 0 →
    (∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), δ f = 0) → (∀ f ∈ C.FunctionSubfieldOver L, δ^[p] f = 0) → X ∈ RationallySpannedDivisors C L →
    X ∈ B.DegreeZeroDivisors Ω C.F → IsLocalEquationFamilyOver C L X γ → h ∈ Δ.FormsWithBoundedPoles 0 → h ∈ C.FunctionSubfieldOver (k0 K k Ω) →
    Δ.av δ 0 X γ (Δ.CartierOperator p h) ^ p = -(D^[p - 1] (Δ.av δ 0 X γ h))

end PadicSections.G.Mv
