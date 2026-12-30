import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def JsU : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ X : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F →
    ∃ y₁ ∈ B.Prin Ω C.F, ∃ (E : C.Dv) (r : ℕ), 0 ≤ E ∧ E.deg = r ∧ r ≤ C.g ∧
      X + y₁ = E - C.nInf r ∧ C.RiemannRochProductSpace X = B.LSp (C.nInf (3 * (C.g : ℤ)) - E)

def SpanningSetOfFieldOfDefinition : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv), X ∈ B.DegreeZeroDivisors Ω C.F → C.fl X ≤ L →
    C.RiemannRochProductSpace X = Submodule.span Ω ((C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan L)

def ExistsMemberWithRationalZeros : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (E : C.Dv) (r : ℕ), IsSepClosed L → 0 ≤ E → E.deg = r →
    r ≤ C.g →
    B.LSp (C.nInf (3 * (C.g : ℤ)) - E) =
      Submodule.span Ω ((B.LSp (C.nInf (3 * (C.g : ℤ)) - E) : Set C.F) ∩ C.RationalRiemannRochSpan L) →
    ∃ (h : C.F) (E₂ : C.Dv), h ≠ 0 ∧ 0 ≤ E₂ ∧
      B.IsDivOf Ω C.F h (E + E₂ - C.nInf (3 * (C.g : ℤ))) ∧ ∀ V ∈ E₂.support, C.IsRationalPointOver L V

def InfinityIsRationalPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, C.IsRationalPointOver L C.inf

theorem spanningSetOfFieldOfDefinition_of_Fl0 (h : CurveWithFormSixthStatement) : SpanningSetOfFieldOfDefinition :=
  fun p K k Ω _ _ _ _ _ _ _ hp hU C hC L X hX hfl => ((h p K k Ω hp hU C hC L X hX).2).1 hfl

theorem curveWithFormFourthStatement_of_spanningSet (hU : JsU) (hS : SpanningSetOfFieldOfDefinition) (hP : ExistsMemberWithRationalZeros) (hI : InfinityIsRationalPoint) : CurveWithFormFourthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC L X hL hX hfl
  obtain ⟨y₁, hy₁, E, r, hE, hEd, hr, hXy, hUX⟩ := hU p K k Ω hp hUm C hC X hX
  have hsp := hS p K k Ω hp hUm C hC L X hX hfl
  rw [hUX] at hsp
  obtain ⟨h, E₂, hh, hE₂, hdiv, hpt⟩ := hP p K k Ω hp hUm C hC L E r hL hE hEd hr hsp
  have hpr : E + E₂ - C.nInf (3 * (C.g : ℤ)) ∈ B.Prin Ω C.F := ⟨h, hh, hdiv⟩
  refine ⟨y₁ - (E + E₂ - C.nInf (3 * (C.g : ℤ))), sub_mem hy₁ hpr, ?_⟩
  have key : X + (y₁ - (E + E₂ - C.nInf (3 * (C.g : ℤ)))) =
      C.nInf (3 * (C.g : ℤ)) - C.nInf r - E₂ := by
    calc _ = (X + y₁) - (E + E₂ - C.nInf (3 * (C.g : ℤ))) := by abel
      _ = _ := by rw [hXy]; abel
  rw [key]
  intro V hV
  by_cases hVi : V = C.inf
  · subst hVi; exact hI p K k Ω hp hUm C hC L
  · apply hpt
    rw [Finsupp.mem_support_iff] at hV ⊢
    intro h0
    apply hV
    simp [Cv.nInf, Ne.symm hVi, h0]

end PadicSections.G.ThetaVarieties
