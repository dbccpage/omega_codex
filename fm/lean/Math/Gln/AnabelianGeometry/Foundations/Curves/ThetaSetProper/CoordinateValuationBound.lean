import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace PBasisTermValuations
open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ne_val_lt {V : HPlace k F} {π : F} (hT : IsUnif V π) {p : ℕ} {x y : F} {i j : ℕ}
    (hij : i < j) (hj : j < p) (h : V.1.valuation x ^ p * V.1.valuation π ^ i =
      V.1.valuation y ^ p * V.1.valuation π ^ j) :
    V.1.valuation x ^ p * V.1.valuation π ^ i = 0 := by
  by_contra h0
  have ha0 : V.1.valuation π ≠ 0 := Voc_unif_ne_zero V hT
  have hapos : 0 < V.1.valuation π := zero_lt_iff.2 ha0
  have hY : V.1.valuation y ≠ 0 := by
    intro hy; apply h0; rw [h, hy, zero_pow (by omega), zero_mul]
  obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hmp : m < p := by omega
  have e1 : V.1.valuation x ^ p = V.1.valuation y ^ p * V.1.valuation π ^ m := by
    rw [pow_add] at h
    apply mul_right_cancel₀ (pow_ne_zero i ha0)
    rw [h]; ac_rfl
  have e2 : V.1.valuation (x / y) ^ p = V.1.valuation π ^ m := by
    rw [map_div₀, div_pow, div_eq_iff (pow_ne_zero _ hY), e1, mul_comm]
  rcases lt_or_ge (V.1.valuation (x / y)) 1 with hl | hl
  · have h3 := hT.2 _ hl
    have h4 : V.1.valuation (x / y) ^ p ≤ V.1.valuation π ^ p := pow_le_pow_left₀ zero_le h3 p
    have h5 : V.1.valuation π ^ p < V.1.valuation π ^ m :=
      pow_lt_pow_right_of_lt_one₀ hapos hT.1 hmp
    rw [e2] at h4
    exact absurd h4 (not_le.2 h5)
  · have h3 : 1 ≤ V.1.valuation (x / y) ^ p := one_le_pow₀ hl
    rw [e2] at h3
    exact absurd h3 (not_le.2 (pow_lt_one₀ zero_le hT.1 hm0))

theorem ne_val {V : HPlace k F} {π : F} (hT : IsUnif V π) {p : ℕ} (w : Fin p → F) {i j : Fin p}
    (hij : i ≠ j) (h0 : V.1.valuation (w i ^ p * π ^ (i : ℕ)) ≠ 0) :
    V.1.valuation (w i ^ p * π ^ (i : ℕ)) ≠ V.1.valuation (w j ^ p * π ^ (j : ℕ)) := by
  intro h
  simp only [map_mul, map_pow] at h h0
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hl | hl
  · exact h0 (ne_val_lt hT hl j.2 h)
  · have := ne_val_lt hT hl i.2 h.symm
    rw [← h] at this
    exact h0 this

theorem term_le {V : HPlace k F} {π : F} (hT : IsUnif V π) {p : ℕ} (w : Fin p → F) (i : Fin p) :
    V.1.valuation (w i ^ p * π ^ (i : ℕ)) ≤ V.1.valuation (∑ s, w s ^ p * π ^ (s : ℕ)) := by
  classical
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨i, Finset.mem_univ _⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
    (fun s => V.1.valuation (w s ^ p * π ^ (s : ℕ))) hne
  rcases eq_or_ne (V.1.valuation (w i0 ^ p * π ^ (i0 : ℕ))) 0 with hz | hz
  · have := hi0 i (Finset.mem_univ _)
    rw [hz] at this
    rw [le_antisymm this zero_le]; exact zero_le
  · rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_univ i0)]
    · exact hi0 i (Finset.mem_univ _)
    · intro s hs
      have hs' : s ≠ i0 := by simpa using hs
      exact lt_of_le_of_ne (hi0 s (Finset.mem_univ _)) (ne_val hT w (Ne.symm hs') hz).symm

theorem coef_bound {V : HPlace k F} {π : F} (hT : IsUnif V π) {p : ℕ} (hp : 0 < p)
    (w : Fin p → F) (hg : V.1.valuation (∑ s, w s ^ p * π ^ (s : ℕ)) ≤ V.1.valuation π ^ (-(p : ℤ)))
    (i : Fin p) : V.1.valuation (π * w i) ≤ 1 := by
  by_contra hc
  push Not at hc
  have ha0 : V.1.valuation π ≠ 0 := Voc_unif_ne_zero V hT
  have ht := (term_le hT w i).trans hg
  have h1 : V.1.valuation (w i ^ p * π ^ (i : ℕ)) * V.1.valuation π ^ p ≤ 1 := by
    calc _ ≤ V.1.valuation π ^ (-(p : ℤ)) * V.1.valuation π ^ p := by gcongr
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ ha0)]
  have e : V.1.valuation (w i ^ p * π ^ (i : ℕ)) * V.1.valuation π ^ p =
      V.1.valuation (π * w i) ^ p * V.1.valuation π ^ (i : ℕ) := by
    simp only [map_mul, map_pow, mul_pow, mul_comm, mul_left_comm]
  rw [e] at h1
  have hc2 : (V.1.valuation π)⁻¹ ≤ V.1.valuation (π * w i) := by
    have hx : V.1.valuation (π * w i)⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc
    have h := hT.2 _ hx
    rw [map_inv₀] at h
    rw [inv_le_comm₀ (zero_lt_iff.2 ha0) (zero_lt_one.trans hc)]
    exact h
  have hca : 1 ≤ V.1.valuation (π * w i) * V.1.valuation π := by
    calc (1 : V.1.ValueGroup) = (V.1.valuation π)⁻¹ * V.1.valuation π := (inv_mul_cancel₀ ha0).symm
      _ ≤ _ := by gcongr
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hi : (i : ℕ) ≤ q := by omega
  have h2 : V.1.valuation π ^ q ≤ V.1.valuation π ^ (i : ℕ) :=
    pow_le_pow_right_of_le_one' hT.1.le hi
  have h3 : V.1.valuation (π * w i) ^ (q + 1) * V.1.valuation π ^ q ≤
      V.1.valuation (π * w i) ^ (q + 1) * V.1.valuation π ^ (i : ℕ) := by gcongr
  have h4 : V.1.valuation (π * w i) ^ (q + 1) * V.1.valuation π ^ q =
      V.1.valuation (π * w i) * (V.1.valuation (π * w i) * V.1.valuation π) ^ q := by
    rw [pow_succ', mul_assoc, mul_pow]
  have h5 : V.1.valuation (π * w i) ≤
      V.1.valuation (π * w i) * (V.1.valuation (π * w i) * V.1.valuation π) ^ q :=
    le_mul_of_one_le_right' (one_le_pow₀ hca)
  rw [h4] at h3
  exact absurd (hc.trans_le (h5.trans h3)) (not_lt.2 h1)

end PBasisTermValuations
end G
end PadicSections

end
