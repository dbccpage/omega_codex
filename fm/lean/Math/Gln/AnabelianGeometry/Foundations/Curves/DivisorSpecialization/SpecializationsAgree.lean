import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.ResidueFieldValues
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.IdentitySpecialization

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SpecializationsAgreeOnPointField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (s₁ : Sp Ω) (u₁' : ValuationSubring C'.F) (rd₁' : u₁' →+* C'.F) (rp₁' : C'.CurvePlace₂ → C'.CurvePlace₂)
    (s₂ : Sp Ω) (u₂' : ValuationSubring C'.F) (rd₂' : u₂' →+* C'.F) (rp₂' : C'.CurvePlace₂ → C'.CurvePlace₂),
    s₁.IsSpecializationOver (k0 K k Ω) → C'.IsCurveReductionAlong (k0 K k Ω) s₁ u₁' rd₁' rp₁' → rp₁' P = C'.inf →
    s₂.IsSpecializationOver (k0 K k Ω) → C'.IsCurveReductionAlong (k0 K k Ω) s₂ u₂' rd₂' rp₂' → rp₂' P = C'.inf →
    ∀ a ∈ C'.ptF (k0 K k Ω) P, ∀ b, s₁.SpecializesTo₂ a b ↔ s₂.SpecializesTo₂ a b

def SpecializationsMoveDivisorsAlike : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ E : IntermediateField K Ω, k0 K k Ω ≤ E →
  ∀ X : C.Dv, X ∈ RationallySpannedDivisors C E → X ∈ PadicSections.B.DegreeZeroDivisors Ω C.F →
  ∀ (s₁ : Sp Ω) (u₁ : ValuationSubring C.F) (rd₁ : u₁ →+* C.F) (rp₁ : C.CurvePlace₂ → C.CurvePlace₂)
    (s₂ : Sp Ω) (u₂ : ValuationSubring C.F) (rd₂ : u₂ →+* C.F) (rp₂ : C.CurvePlace₂ → C.CurvePlace₂),
    s₁.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s₁ u₁ rd₁ rp₁ →
    s₂.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s₂ u₂ rd₂ rp₂ →
    (∀ a ∈ E, ∀ b, s₁.SpecializesTo₂ a b ↔ s₂.SpecializesTo₂ a b) →
    Finsupp.mapDomain rp₁ X - Finsupp.mapDomain rp₂ X ∈ PadicSections.B.Prin Ω C.F

theorem reductionsAgreeOnDivisors_of_specializations (hto : SpecializationsAgreeOnPointField) (hmd : SpecializationsMoveDivisorsAlike) : ReductionsAgreeOnDivisors := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC C' hC' P hP X hXG hX0 s₁ u₁ rd₁ rp₁ u₁' rd₁' rp₁'
    s₂ u₂ rd₂ rp₂ u₂' rd₂' rp₂' hO₁ hR₁ hR₁' hP₁ hO₂ hR₂ hR₂' hP₂
  exact hmd p K k Ω hp hU C hC _ (PointFieldComparison.le_pointField₃ C' _ P) X hXG hX0 s₁ u₁ rd₁ rp₁ s₂ u₂ rd₂ rp₂
    hO₁ hR₁ hO₂ hR₂
    (hto p K k Ω hp hU C' hC' P hP s₁ u₁' rd₁' rp₁' s₂ u₂' rd₂' rp₂' hO₁ hR₁' hP₁ hO₂ hR₂' hP₂)

theorem specializationsAgreeOnPointField_of (hJ8L : J8L) : SpecializationsAgreeOnPointField := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C' hC' P hP s₁ u₁' rd₁' rp₁' s₂ u₂' rd₂' rp₂' hO₁ hR₁ hP₁
    hO₂ hR₂ hP₂ a ha b
  have : IsAlgClosed Ω := hU.2.2.1
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  obtain ⟨f, hf, hfP, rfl⟩ := exists_value_eq_of_mem_pointField hC'.1 _ P ha
  have hL₁ := (hJ8L p K k Ω hp hU C' hC' s₁ u₁' rd₁' rp₁' hO₁ hR₁).2.2 _ hCl hO₁ f hf P
  have hL₂ := (hJ8L p K k Ω hp hU C' hC' s₂ u₂' rd₂' rp₂' hO₂ hR₂).2.2 _ hCl hO₂ f hf P
  rw [hP₁] at hL₁
  rw [hP₂] at hL₂
  have key : ∀ (s : Sp Ω), ((f ∈ C'.inf.1 ↔ f ∈ P.1 ∧ C'.vl P f ∈ s.w) ∧
      (f ∈ C'.inf.1 → s.SpecializesTo₂ (C'.vl P f) (C'.vl C'.inf f))) →
      (s.SpecializesTo₂ (C'.vl P f) b ↔ f ∈ C'.inf.1 ∧ b = C'.vl C'.inf f) := by
    intro s ⟨h1, h2⟩
    constructor
    · rintro ⟨hw, rfl⟩
      have hi : f ∈ C'.inf.1 := h1.mpr ⟨hfP, hw⟩
      obtain ⟨hw', e⟩ := h2 hi
      exact ⟨hi, e⟩
    · rintro ⟨hi, rfl⟩
      exact h2 hi
  rw [key s₁ hL₁, key s₂ hL₂]

end PadicSections.G.Mv
