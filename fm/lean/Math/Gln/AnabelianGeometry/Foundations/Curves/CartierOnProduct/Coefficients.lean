import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Formula
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.RootRationality

noncomputable section

open Classical Finset

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem cartier_coordinate_pow {p : ℕ} (hp : p.Prime) [CharP C.F p] (Δ : CoordinateDerivation₂ C)
    (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (hsl : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h)
    (hz : ∀ h : C.F, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f)
    (hfix : ∀ h : C.F, Δ.CartierOperator p h = h ↔ ∃ f ≠ 0, h = Δ.dl f) (n : ℕ) (hn : n + 1 < 2 * p) :
    Δ.CartierOperator p (Δ.t₀ ^ n) = if n = p - 1 then 1 else 0 := by
  have hp0 := hp.pos
  have small : ∀ m, m < p → Δ.CartierOperator p (Δ.t₀ ^ m) = if m = p - 1 then 1 else 0 := by
    intro m hm
    have h := PadicSections.G.CartierSumValues.cartier_sum_pow_char_mul_pow C hp Δ hadd hsl hz hfix (fun r => if r = m then 1 else 0)
    have e : (∑ r ∈ range p, (if r = m then (1 : C.F) else 0) ^ p * Δ.t₀ ^ r) = Δ.t₀ ^ m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb, zero_pow hp.ne_zero]
      · intro hm'; exact absurd (Finset.mem_range.2 hm) hm'
    rw [e] at h
    rw [h]
    by_cases hm1 : m = p - 1
    · simp [hm1]
    · rw [if_neg (Ne.symm hm1), if_neg hm1]
  by_cases hnp : n < p
  · exact small n hnp
  · have e : Δ.t₀ ^ n = Δ.t₀ ^ p * Δ.t₀ ^ (n - p) := by
      rw [← pow_add]; congr 1; omega
    rw [e, hsl, small (n - p) (by omega), if_neg (by omega), if_neg (by omega), mul_zero]

theorem cartier_coordinate_pow_mul_sum {p : ℕ} (hp : p.Prime) [CharP C.F p] (Δ : CoordinateDerivation₂ C)
    (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (hsl : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h)
    (hz : ∀ h : C.F, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f)
    (hfix : ∀ h : C.F, Δ.CartierOperator p h = h ↔ ∃ f ≠ 0, h = Δ.dl f) (a : ℕ → C.F) (k : ℕ) (hk : k < p) :
    Δ.CartierOperator p (Δ.t₀ ^ k * ∑ i ∈ range p, a i ^ p * Δ.t₀ ^ i) = a (p - 1 - k) := by
  have hca0 : Δ.CartierOperator p 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → C.F), Δ.CartierOperator p (∑ r ∈ s, F r) = ∑ r ∈ s, Δ.CartierOperator p (F r) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simpa using hca0
    | insert x s hx ih => rw [sum_insert hx, sum_insert hx, hadd, ih]
  rw [Finset.mul_sum, hsum]
  have e : ∀ i ∈ range p, Δ.CartierOperator p (Δ.t₀ ^ k * (a i ^ p * Δ.t₀ ^ i)) =
      if i = p - 1 - k then a i else 0 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [show Δ.t₀ ^ k * (a i ^ p * Δ.t₀ ^ i) = a i ^ p * Δ.t₀ ^ (i + k) by ring, hsl,
      cartier_coordinate_pow hp Δ hadd hsl hz hfix (i + k) (by omega)]
    rcases eq_or_ne i (p - 1 - k) with h | h
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

end

end PadicSections.G
