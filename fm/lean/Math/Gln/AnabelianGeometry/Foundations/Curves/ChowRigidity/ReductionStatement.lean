import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.VanishingStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationCommutesWithReduction₂ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
    (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
      rp' P = C'.inf → Finsupp.mapDomain rp X ∈ B.Prin Ω C.F) →
  ∀ (L₁ : IntermediateField K Ω) (b : Ω), L₁ ≤ k0 K k Ω → b ∈ k0 K k Ω → b ^ p ∈ L₁ → b ∉ L₁ →
  ∀ (D : Ω → Ω) (δ : C.F → C.F) (y : C.Dv) (γ : C.CurvePlace₂ → C.F),
    DerOn (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}).toSubfield D →
    (∀ a ∈ C'.ptF L₁ P, D a = 0) → D b = 1 →
    IsDerivationLiftToFunctions C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) D δ →
    Δ.IsPolarPartOfDerivation (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) δ (Finsupp.single C.inf 0) →
    (∀ f ∈ C.FunctionSubfieldOver (C'.ptF L₁ P), δ f = 0) →
    y ∈ B.Prin Ω C.F → X + y ∈ RationallySpannedDivisors C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) →
    IsLocalEquationFamilyOver C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) (X + y) γ →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' → rp' P = C'.inf →
    ∀ f ∈ C.FunctionSubfieldOver (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}), ∀ hf : f ∈ u,
      ∃ hδf : δ f ∈ u, rd ⟨δ f, hδf⟩ = δ (rd ⟨f, hf⟩) ∧
        rd ⟨f, hf⟩ ∈ C.FunctionSubfieldOver (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b})

def ReducedRiemannRochSpanned : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
    (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
      rp' P = C'.inf → Finsupp.mapDomain rp X ∈ B.Prin Ω C.F) →
  ∀ (L₁ : IntermediateField K Ω) (b : Ω), L₁ ≤ k0 K k Ω → b ∈ k0 K k Ω → b ^ p ∈ L₁ → b ∉ L₁ →
  ∀ (D : Ω → Ω) (δ : C.F → C.F) (y : C.Dv) (γ : C.CurvePlace₂ → C.F),
    DerOn (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}).toSubfield D →
    (∀ a ∈ C'.ptF L₁ P, D a = 0) → D b = 1 →
    IsDerivationLiftToFunctions C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) D δ →
    Δ.IsPolarPartOfDerivation (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) δ (Finsupp.single C.inf 0) →
    (∀ f ∈ C.FunctionSubfieldOver (C'.ptF L₁ P), δ f = 0) →
    y ∈ B.Prin Ω C.F → X + y ∈ RationallySpannedDivisors C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) →
    IsLocalEquationFamilyOver C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) (X + y) γ →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' → rp' P = C'.inf →
    C.IsSpannedOverSubfield (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) (B.LSp (Finsupp.mapDomain rp (X + y)))

end PadicSections.G.Mv
