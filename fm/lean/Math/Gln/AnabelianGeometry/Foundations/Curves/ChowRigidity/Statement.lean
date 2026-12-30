import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ClassDescentDegreePStep : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
    (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
      rp' P = C'.inf → Finsupp.mapDomain rp X ∈ B.Prin Ω C.F) →
  ∀ (L₁ L₂ : IntermediateField K Ω) (b : Ω), L₁ ≤ k0 K k Ω → b ∈ k0 K k Ω → b ^ p ∈ L₁ →
    L₂ ≤ L₁ ⊔ IntermediateField.adjoin K {b} → C.fl X ≤ C'.ptF L₂ P → C.fl X ≤ C'.ptF L₁ P

def ClassOverInseparableTower : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
    (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
      rp' P = C'.inf → Finsupp.mapDomain rp X ∈ B.Prin Ω C.F) →
  ∃ S : Finset Ω, (∀ a ∈ S, a ∈ k0 K k Ω ∧ ∃ e : ℕ, a ^ p ^ e ∈ (⊥ : IntermediateField K Ω)) ∧
    C.fl X ≤ C'.ptF (IntermediateField.adjoin K (S : Set Ω)) P

end PadicSections.G.Mv
