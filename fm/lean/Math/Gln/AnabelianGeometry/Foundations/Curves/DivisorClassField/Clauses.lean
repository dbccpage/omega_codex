import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def DivisorClassFieldSecondClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ X : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F → ∀ y ∈ B.Prin Ω C.F, C.fl (X + y) = C.fl X ∧ C.fl y = ⊥

def DivisorClassFieldThirdClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ X : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F → ∀ σ : Ω ≃ₐ[K] Ω, C.fl (C.gs σ X) = (C.fl X).map σ.toAlgHom

def DivisorClassFieldFourthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ X : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F → ∀ σ : Ω ≃ₐ[K] Ω,
    (C.gs σ X - X ∈ B.Prin Ω C.F ↔ ∀ a ∈ C.fl X, σ a = a)

def DivisorClassFieldFifthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ X : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F → Algebra.trdeg K (C.fl X) ≤ C.g

def DivisorClassFieldSixthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ X Y : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F → Y ∈ B.DegreeZeroDivisors Ω C.F → C.fl (X - Y) ≤ C.fl X ⊔ C.fl Y

def DivisorClassFieldSeventhClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv), X ∈ B.DegreeZeroDivisors Ω C.F →
    (∀ a ∈ C.fl X, a ^ p ∈ L) → C.fl (p • X) ≤ L

theorem divisorClassField_of_clauses (h2 : DivisorClassFieldSecondClause) (h3 : DivisorClassFieldThirdClause) (h4 : DivisorClassFieldFourthClause)
    (h5 : DivisorClassFieldFifthClause) (h6 : DivisorClassFieldSixthClause) (h7 : DivisorClassFieldSeventhClause) : J5 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L X Y hX hY
  exact ⟨(curveWithFormSixthStatement_holds p K k Ω hp hU C hC L X hX).1,
    fun y hy => h2 p K k Ω hp hU C hC X hX y hy,
    fun σ => h3 p K k Ω hp hU C hC X hX σ,
    fun σ => h4 p K k Ω hp hU C hC X hX σ,
    h5 p K k Ω hp hU C hC X hX,
    h6 p K k Ω hp hU C hC X Y hX hY,
    h7 p K k Ω hp hU C hC L X hX⟩

end PadicSections.G.ThetaVarieties
