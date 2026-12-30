import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Reduction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def ExistsNonspecialRationalPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∃ P : Fin C.g → C.CurvePlace₂, Function.Injective P ∧ (∀ j, C.IsRationalPointOver (k0 K k Ω) (P j)) ∧ C.ℓ (C.PlaceSumDivisor₂ P) = 1

def TorsionReductionClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (P : Fin C.g → C.CurvePlace₂) (A : C.Dv), s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    Function.Injective P → (∀ j, C.IsRationalPointOver (k0 K k Ω) (P j)) → C.ℓ (C.PlaceSumDivisor₂ P) = 1 →
    A ∈ B.DegreeZeroDivisors Ω C.F → Finsupp.mapDomain rp A = 0 →
    ∃ Q : Fin C.g → C.CurvePlace₂, (∀ j, rp (Q j) = P j) ∧ A + C.PlaceSumDivisor₂ P - C.PlaceSumDivisor₂ Q ∈ B.Prin Ω C.F

def TorsionDifferenceLocalRigidity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (m : ℕ) (P Q : Fin C.g → C.CurvePlace₂), IsAlgClosedFiniteTrdeg L → s.IsSpecializationOver L → (∀ a b, s.SpecializesTo₂ a b → b ∈ L) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → Function.Injective P → (∀ j, C.IsRationalPointOver (k0 K k Ω) (P j)) →
    C.ℓ (C.PlaceSumDivisor₂ P) = 1 → (∀ j, rp (Q j) = P j) → ¬ p ∣ m →
    m • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) ∈ B.Prin Ω C.F → C.PlaceSumDivisor₂ Q = C.PlaceSumDivisor₂ P

theorem torsionKernelOfReductionTrivial_of_parts (h1 : ExistsNonspecialRationalPoints) (h2 : TorsionReductionClause) (h3 : TorsionDifferenceLocalRigidity) : TorsionKernelOfReductionTrivial := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC L s u rd rp m A hL hsL hs2 hRj hpm hA hmd hmA
  have hk : k0 K k Ω ≤ L := baseFixedField_le_of_closed hUm L hL
  have hs0 : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  obtain ⟨P, hPi, hPt, hPl⟩ := h1 p K k Ω hp hUm C hC
  obtain ⟨Q, hQ, hAQ⟩ := h2 p K k Ω hp hUm C hC s u rd rp P A hs0 hRj hPi hPt hPl hA hmd
  have hm : m • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) ∈ B.Prin Ω C.F := by
    have e : m • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) = m • A - m • (A + C.PlaceSumDivisor₂ P - C.PlaceSumDivisor₂ Q) := by
      rw [← smul_sub]; congr 1; abel
    rw [e]; exact sub_mem hmA (AddSubgroup.nsmul_mem _ hAQ m)
  have hEq := h3 p K k Ω hp hUm C hC L s u rd rp m P Q hL hsL hs2 hRj hPi hPt hPl hQ hpm hm
  have e : A = A + C.PlaceSumDivisor₂ P - C.PlaceSumDivisor₂ Q := by rw [hEq]; abel
  rw [e]; exact hAQ

end PadicSections.G.ThetaVarieties
