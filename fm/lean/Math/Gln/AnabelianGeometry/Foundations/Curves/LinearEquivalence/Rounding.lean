import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

open B

theorem rounding_add_mul (l : ℕ) (hl : 0 < l) (i q : ℤ) : Lrh l (i + l * q) = Lrh l i + q := by
  unfold Lrh
  have h : (2 : ℤ) * l ≠ 0 := by omega
  rw [show 2 * (i + (l:ℤ) * q) + l = (2 * i + l) + q * (2 * l) by ring]
  exact Int.add_mul_ediv_right _ _ h

theorem rounding_neg (l : ℕ) (hl : Odd l) (i : ℤ) : Lrh l (-i) = -Lrh l i := by
  unfold Lrh
  obtain ⟨m, hm⟩ := hl
  have hlz : (l : ℤ) = 2 * m + 1 := by exact_mod_cast hm
  have hn : (0 : ℤ) < 2 * l := by omega
  have h1 := Int.emod_add_mul_ediv (2 * i + (l:ℤ)) (2 * l)
  have h2 := Int.emod_nonneg (2 * i + (l:ℤ)) (ne_of_gt hn)
  have h3 := Int.emod_lt_of_pos (2 * i + (l:ℤ)) hn
  generalize (2 * i + (l:ℤ)) / (2 * l) = Q at h1 ⊢
  generalize (2 * i + (l:ℤ)) % (2 * l) = R at h1 h2 h3
  have hr : R ≠ 0 := by
    intro h0
    rw [h0, zero_add] at h1
    have : 2 * i + (l:ℤ) = 2 * ((l:ℤ) * Q) := by linarith
    generalize (l:ℤ) * Q = x at this
    omega
  have key := ((Int.ediv_emod_unique (a := 2 * -i + (l:ℤ)) (r := 2 * l - R) (q := -Q) hn).2
    ⟨by linear_combination (-1 : ℤ) * h1, by omega, by omega⟩).1
  exact key

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisorCoefficientRounding_apply (l : ℕ) (j : ℤ) (D : HDiv k F) (V : HPlace k F) :
    DivisorCoefficientRounding l j D V = Lrh l (j * D V) := by
  simp only [DivisorCoefficientRounding, Finsupp.mapRange_apply]

theorem divisorCoefficientRounding_add_mul (l : ℕ) (hl : 0 < l) (j q : ℤ) (X : HDiv k F) :
    DivisorCoefficientRounding l (j + l * q) X = DivisorCoefficientRounding l j X + q • X := by
  ext V
  simp only [divisorCoefficientRounding_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [show (j + l * q) * X V = j * X V + l * (q * X V) by ring, rounding_add_mul l hl]

theorem rounded_divisor_neg (l : ℕ) (hl : Odd l) (j : ℤ) (X : HDiv k F) : DivisorCoefficientRounding l (-j) X = -DivisorCoefficientRounding l j X := by
  ext V
  simp only [divisorCoefficientRounding_apply, Finsupp.neg_apply]
  rw [neg_mul, rounding_neg l hl]

theorem divisorCoefficientRounding_normalForm (l : ℕ) (hl : Odd l) (N : DisjointReducedDivisorNormalForm l k F) (D : HDiv k F) (j : ℕ) :
    DivisorCoefficientRounding l (j : ℤ) (N.sum + (l : ℤ) • D) = N.M D j := by
  have hl0 : 0 < l := hl.pos
  ext V
  simp only [divisorCoefficientRounding_apply, DisjointReducedDivisorNormalForm.sum, DisjointReducedDivisorNormalForm.M, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.finsetSum_apply]
  by_cases h : ∃ c, N.E c V ≠ 0
  · obtain ⟨c, hc⟩ := h
    have hcl : c < l := by
      by_contra hlt
      have := N.range c (Or.inr (by omega))
      exact hc (by rw [this, Finsupp.zero_apply])
    have hs1 : ∑ x ∈ Finset.range l, (x : ℤ) * N.E x V = c * N.E c V := by
      rw [Finset.sum_eq_single c]
      · intro b _ hb; rw [N.disj c b V (Ne.symm hb) hc, mul_zero]
      · intro hn; exact absurd (Finset.mem_range.2 hcl) hn
    have hs2 : ∑ x ∈ Finset.range l, Lrh l ((j:ℤ) * x) * N.E x V = Lrh l ((j:ℤ) * c) * N.E c V := by
      rw [Finset.sum_eq_single c]
      · intro b _ hb; rw [N.disj c b V (Ne.symm hb) hc, mul_zero]
      · intro hn; exact absurd (Finset.mem_range.2 hcl) hn
    rw [hs1, hs2]
    rcases N.red c V with h1 | h1 | h1
    · rw [h1, show (j:ℤ) * (c * 1 + l * D V) = j * c + l * (j * D V) by ring, rounding_add_mul l hl0]
      ring
    · rw [h1, show (j:ℤ) * (c * -1 + l * D V) = -(j * c) + l * (j * D V) by ring,
        rounding_add_mul l hl0, rounding_neg l hl]
      ring
    · exact absurd h1 hc
  · push Not at h
    simp only [h, mul_zero, Finset.sum_const_zero, zero_add]
    rw [show (j:ℤ) * (l * D V) = 0 + l * (j * D V) by ring, rounding_add_mul l hl0, Lrh_zero]
    ring

end

end G
end PadicSections
