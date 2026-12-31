import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.SectionValues
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.ArithmeticBound

noncomputable section

open Classical

namespace PadicSections.G.DegreeCountFromComparison

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeDimensionBounds PadicSections.G.DegreeArithmeticInequality

def DegreeGradedComparison : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, T.Gen h (k0 K k Ω) X → ∃ M c : ℕ, 2 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
    Module.finrank (k0 K k Ω) (SectionValueSpan K k Ω T (p ^ 2 * M * n) X) ≤
      IntermediateField.relfinrank (SectionRatioField K k Ω T (p • X)) (SectionRatioField K k Ω T X) *
        Module.finrank (k0 K k Ω) (SectionValueSpan K k Ω T (M * (n + c)) (p • X))

theorem degreeCount_of_parts2 (hL : MultiplicationDegreeLowerBound) (hB : DegreeUpperBound) (hC : DegreeGradedComparison) : DegreeCount := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X hX
  obtain ⟨m, c, hm, hcore⟩ := hC p K k Ω hp hU h T hT X hX
  have hp2 : 2 ≤ p := hp.two_le
  apply pow_two_mul_le_of_forall_le (p := p) (m := m) (c := c) (by omega) (by omega)
  intro j hj
  have hx : 4 ≤ p * m * j := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp2 hm) hj
    simpa using this
  obtain ⟨y, hy⟩ : ∃ y, p * m * j = y + 1 := ⟨p * m * j - 1, by omega⟩
  have hj' : p * m * j - 1 = y := by omega
  have h2 : 2 ≤ p * m * j - 1 := by omega
  have hnd : ¬ p ∣ p * m * j - 1 := by
    intro hd
    have h1 : p ∣ p * m * j := ⟨m * j, by ring⟩
    have := Nat.dvd_sub h1 hd
    rw [show p * m * j - (p * m * j - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hN : (p * m * j - 1) ^ 2 + 2 ≤ p ^ 2 * m * (m * j ^ 2) := by
    have e : p ^ 2 * m * (m * j ^ 2) = (y + 1) ^ 2 := by rw [← hy]; ring
    rw [hj', e]
    nlinarith
  have lb := hL p K k Ω hp hU h T hT X hX (p * m * j - 1) (p ^ 2 * m * (m * j ^ 2)) h2 hnd hN
  have hn1 : 1 ≤ m * j ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have cr := hcore (m * j ^ 2) hn1
  have hN2 : 2 ≤ m * (m * j ^ 2 + c) := by nlinarith
  have ub := hB p K k Ω hp hU h T hT (p • X) (m * (m * j ^ 2 + c)) hN2
  have hmono : (m * (m * j ^ 2 + c)) ^ h ≤ (m ^ 2 * (j ^ 2 + c)) ^ h := by
    apply Nat.pow_le_pow_left
    have hmm : m ≤ m ^ 2 := by nlinarith
    calc m * (m * j ^ 2 + c) = m ^ 2 * j ^ 2 + m * c := by ring
      _ ≤ m ^ 2 * j ^ 2 + m ^ 2 * c := by gcongr
      _ = m ^ 2 * (j ^ 2 + c) := by ring
  exact lb.trans (cr.trans (Nat.mul_le_mul_left _ (ub.trans hmono)))

end PadicSections.G.DegreeCountFromComparison
