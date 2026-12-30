import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CurveDescentToBase

def DnPt : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∃ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsRationalPointOver ⊥ v

def CurveModelAtRationalPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∀ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsRationalPointOver ⊥ v → (Cv.dn K C F₁ v).IsCurveModel

def DnE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∀ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsCurveModel →
    ∀ E : IntermediateField k Ω,
      (Cv.dn K C F₁ v).FunctionSubfieldOver (E.restrictScalars K) = C.FunctionSubfieldOver E ∧
      RationallySpannedDivisors (Cv.dn K C F₁ v) (E.restrictScalars K) = RationallySpannedDivisors C E ∧
      (∀ X ∈ B.DegreeZeroDivisors Ω C.F, (Cv.dn K C F₁ v).fl X ≤ E.restrictScalars K ↔ C.fl X ≤ E) ∧
      ∀ P : C.CurvePlace₂, ((Cv.dn K C F₁ v).ptF (E.restrictScalars K) P : Set Ω) = C.ptF E P ∧
        ((Cv.dn K C F₁ v).IsGenericPointOver (E.restrictScalars K) P ↔ C.IsGenericPointOver E P) ∧
        ((Cv.dn K C F₁ v).IsRationalPointOver (E.restrictScalars K) P ↔ C.IsRationalPointOver E P)

def DnR : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∀ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsCurveModel →
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      (Cv.dn K C F₁ v).IsCurveReductionAlong (k0 K k Ω) s u rd rp ↔ C.IsCurveReductionAlong (k0 k k Ω) s u rd rp

theorem curveFormAuxiliaryA_of_curveModel (hPt : DnPt) (hMd : CurveModelAtRationalPoint) (hE : DnE) (hR : DnR) : CurveFormAuxiliaryA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF
  obtain ⟨v, hv⟩ := hPt p K k Ω hp hU hU' hK C hC F₁ hF
  have hM := hMd p K k Ω hp hU hU' hK C hC F₁ hF v hv
  exact ⟨v, hM, hE p K k Ω hp hU hU' hK C hC F₁ hF v hM, hR p K k Ω hp hU hU' hK C hC F₁ hF v hM⟩

end CurveDescentToBase

end PadicSections.G.Mv
