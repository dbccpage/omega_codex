import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def ExistsGenericTuple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∃ P, C.IsIndependentGenericPoints L P

def GenericClassesOfGenericTuples : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    ∀ X ∈ B.DegreeZeroDivisors Ω C.F, C.Gen L X ↔ ∃ P, C.IsIndependentGenericPoints L P ∧ X - (C.PlaceSumDivisor₂ P - C.nInf C.g) ∈ B.Prin Ω C.F

def GenericTupleSpecializes : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ P, C.IsIndependentGenericPoints L P →
    ∀ Q : Fin C.g → C.CurvePlace₂, ∃ s : Sp Ω, s.IsSpecializationOver L ∧ ∀ (u : ValuationSubring C.F) (rd : u →+* C.F)
        (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → ∀ j, rp (P j) = Q j

def GenericTuplesConjugate : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ P, C.IsIndependentGenericPoints L P →
    ∀ Q, C.IsIndependentGenericPoints L Q → ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ ∀ j, C.gp σ (P j) = Q j

theorem genericTuples_of_clauses (hE : ExistsGenericTuple) (hG : GenericClassesOfGenericTuples) (hS : GenericTupleSpecializes) (hT : GenericTuplesConjugate) :
    J6 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L hL
  exact ⟨hE p K k Ω hp hU C hC L hL, fun X hX => hG p K k Ω hp hU C hC L hL X hX,
    fun P hP => ⟨hS p K k Ω hp hU C hC L hL P hP, hT p K k Ω hp hU C hC L hL P hP⟩⟩

end PadicSections.G.ThetaVarieties
