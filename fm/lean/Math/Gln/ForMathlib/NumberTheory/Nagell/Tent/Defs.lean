import Gln.ForMathlib.Analysis.SmoothTent.Basic
import Gln.ForMathlib.BasicLemmas

namespace Science.Nagell

export ContourModels.Lines (tent)

theorem tent_eq_zero {t : ℝ} (h : t ≤ -1 ∨ 1 ≤ t) : tent t = 0 := ContourModels.Lines.tent_eq_zero (le_abs'.2 h)

private theorem sum_tent (t : ℝ) : ∑ m ∈ ({-⌊t⌋ - 1, -⌊t⌋} : Finset ℤ), tent (m + t) = 1 := by
  rw [Finset.sum_pair (by omega)]
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  unfold tent
  push_cast
  rw [Real.smoothTransition.zero_of_nonpos (x := -(⌊t⌋ : ℝ) - 1 + t) (by linarith),
    Real.smoothTransition.one_of_one_le (x := -(⌊t⌋ : ℝ) + t + 1) (by linarith),
    show -(⌊t⌋ : ℝ) - 1 + t + 1 = -(⌊t⌋ : ℝ) + t by ring]
  ring

private theorem tent_eq_zero_of_notMem {t : ℝ} {m : ℤ} (h : m ∉ ({-⌊t⌋ - 1, -⌊t⌋} : Finset ℤ)) : tent (m + t) = 0 := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  apply tent_eq_zero
  rcases lt_or_ge m (-⌊t⌋) with h3 | h3
  · left
    have : (m : ℝ) ≤ -(⌊t⌋ : ℝ) - 2 := by exact_mod_cast (show m ≤ -⌊t⌋ - 2 by omega)
    linarith
  · right
    have : -(⌊t⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show -⌊t⌋ + 1 ≤ m by omega)
    linarith

theorem hasSum_prod_tent {T ι : Type*} [Fintype T] [Fintype ι] (t : ι → ℝ) :
    HasSum (fun a : T × (ι → ℤ) => ∏ i, tent (a.2 i + t i)) (Fintype.card T) := by
  classical
  have := hasSum_sum_of_ne_finset_zero (f := fun a : T × (ι → ℤ) => ∏ i, tent (a.2 i + t i))
    (s := Finset.univ ×ˢ Fintype.piFinset fun i => ({-⌊t i⌋ - 1, -⌊t i⌋} : Finset ℤ)) (L := .unconditional _) (by
      intro a ha
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset, not_forall] at ha
      obtain ⟨i, hi⟩ := ha
      exact Finset.prod_eq_zero (Finset.mem_univ i) (tent_eq_zero_of_notMem hi))
  convert this using 1
  rw [Finset.sum_product]
  simp only
  rw [← Finset.prod_univ_sum (f := fun i (m : ℤ) => tent (m + t i))]
  simp only [sum_tent, Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Science.Nagell

namespace Science.HeckeL

export ContourModels.Lines (contDiff_tent)

open Science.Nagell (tent)

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

end Science.HeckeL
