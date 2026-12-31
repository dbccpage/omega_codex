import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_pow_mul_uniformizer_pow_ne₂ (V : HPlace k F) {π : F} (hπ : IsUnif V π) {q i j : ℕ} (hij : i < j)
    (hjq : j < q) {x y : F} (hy : y ≠ 0) :
    V.1.valuation x ^ q * V.1.valuation π ^ i ≠ V.1.valuation y ^ q * V.1.valuation π ^ j := by
  intro h
  have hπ0 : V.1.valuation π ≠ 0 := Voc_unif_ne_zero V hπ
  have hy0 : V.1.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hsplit : V.1.valuation π ^ j = V.1.valuation π ^ (j - i) * V.1.valuation π ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hij.le]
  have hi0 : V.1.valuation π ^ i ≠ 0 := pow_ne_zero _ hπ0
  have h1 : V.1.valuation x ^ q = V.1.valuation y ^ q * V.1.valuation π ^ (j - i) := by
    apply mul_right_cancel₀ hi0
    rw [h, hsplit, mul_assoc]
  have h2 : V.1.valuation (x / y) ^ q = V.1.valuation π ^ (j - i) := by
    rw [map_div₀, div_pow, h1, mul_div_cancel_left₀ _ (pow_ne_zero _ hy0)]
  have hlt : V.1.valuation π ^ (j - i) < 1 := pow_lt_one₀ zero_le hπ.1 (by omega)
  have hxy : V.1.valuation (x / y) < 1 := by
    by_contra hc
    push Not at hc
    have h3 := one_le_pow₀ (n := q) hc
    rw [h2] at h3
    exact absurd hlt (not_lt.2 h3)
  have hle := hπ.2 _ hxy
  have h3 : V.1.valuation (x / y) ^ q ≤ V.1.valuation π ^ q := pow_le_pow_left₀ zero_le hle q
  have h4 : V.1.valuation π ^ q < V.1.valuation π ^ (j - i) :=
    pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hπ0) hπ.1 (by omega)
  rw [h2] at h3
  exact absurd h4 (not_lt.2 h3)

theorem valuation_term_le_valuation_sum (V : HPlace k F) {π : F} (hπ : IsUnif V π) {q : ℕ} (b : ℕ → F) :
    ∀ n < q, V.1.valuation (b n ^ q * π ^ n) ≤
      V.1.valuation (∑ s ∈ Finset.range q, b s ^ q * π ^ s) := by
  classical
  intro n hn
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range q)
    (fun s => V.1.valuation (b s ^ q * π ^ s)) ⟨n, Finset.mem_range.2 hn⟩
  by_cases h0 : V.1.valuation (b j ^ q * π ^ j) = 0
  · have h1 := hmax n (Finset.mem_range.2 hn)
    rw [h0] at h1
    exact h1.trans zero_le
  rw [V.1.valuation.map_sum_eq_of_lt hj ?_]
  · exact hmax n (Finset.mem_range.2 hn)
  intro s hs
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hs
  refine lt_of_le_of_ne (hmax s hs.1) ?_
  intro he
  have hq : q ≠ 0 := by omega
  have hbj : b j ≠ 0 := by
    rintro h; apply h0; simp [h, zero_pow hq]
  have hjq := Finset.mem_range.1 hj
  have hsq := Finset.mem_range.1 hs.1
  simp only [map_mul, map_pow] at he
  rcases lt_or_gt_of_ne hs.2 with hlt | hlt
  · exact valuation_pow_mul_uniformizer_pow_ne₂ V hπ hlt hjq hbj he
  · have hbs : b s ≠ 0 := by
      rintro h; apply h0; rw [map_mul, map_pow, map_pow, ← he]; simp [h, zero_pow hq]
    exact valuation_pow_mul_uniformizer_pow_ne₂ V hπ hlt hsq hbs he.symm

theorem valuation_eval_le_of_terms_le (V : HPlace k F) (π : F) (P : F[X]) (γ : V.1.ValueGroup)
    (h : ∀ n, V.1.valuation (P.coeff n) * V.1.valuation π ^ n ≤ γ) :
    V.1.valuation (P.eval π) ≤ γ := by
  rw [eval_eq_sum_range]
  refine V.1.valuation.map_sum_le fun n _ => ?_
  rw [map_mul, map_pow]
  exact h n

theorem eval_map_eq_sum_coeff_pow_mul {q : ℕ} (f : F →+* F) (hf : ∀ x, f x = x ^ q) (Q : F[X])
    (hQ : Q.natDegree < q) (π : F) :
    (Q.map f).eval π = ∑ s ∈ Finset.range q, Q.coeff s ^ q * π ^ s := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) hQ)]
  simp only [coeff_map, hf]

theorem coeff_mem_place_of_eval_map_mem (V : HPlace k F) {π : F} (hπ : IsUnif V π) {q : ℕ} (f : F →+* F)
    (hf : ∀ x, f x = x ^ q) (Q : F[X]) (hQ : Q.natDegree < q) (hm : (Q.map f).eval π ∈ V.1) :
    ∀ n, Q.coeff n ∈ V.1 := by
  intro n
  by_cases hn : n < q
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact V.1.zero_mem
  rw [eval_map_eq_sum_coeff_pow_mul f hf Q hQ] at hm
  have h1 := (valuation_term_le_valuation_sum V hπ (fun s => Q.coeff s) n hn).trans ((V.1.valuation_le_one_iff _).2 hm)
  by_contra hc
  have hne : Q.coeff n ≠ 0 := by rintro h; rw [h] at hc; exact hc V.1.zero_mem
  have hgt : 1 < V.1.valuation (Q.coeff n) := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hc
  have hy : V.1.valuation (Q.coeff n)⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  have hyπ := hπ.2 _ hy
  have he : π ^ n = (Q.coeff n ^ q * π ^ n) * (Q.coeff n)⁻¹ ^ q := by
    rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
  have h2 : V.1.valuation π ^ n ≤ V.1.valuation π ^ q := by
    calc V.1.valuation π ^ n = V.1.valuation (π ^ n) := (map_pow _ _ _).symm
      _ = V.1.valuation (Q.coeff n ^ q * π ^ n) * V.1.valuation (Q.coeff n)⁻¹ ^ q := by
          rw [← map_pow V.1.valuation (Q.coeff n)⁻¹, ← map_mul, ← he]
      _ ≤ 1 * V.1.valuation (Q.coeff n)⁻¹ ^ q := by gcongr
      _ ≤ V.1.valuation π ^ q := by rw [one_mul]; exact pow_le_pow_left₀ zero_le hyπ q
  have h4 : V.1.valuation π ^ q < V.1.valuation π ^ n :=
    pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V hπ)) hπ.1 hn
  exact absurd h4 (not_lt.2 h2)

theorem eq_zero_of_eval_map_uniformizer_eq_zero (V : HPlace k F) {π : F} (hπ : IsUnif V π) {q : ℕ} (f : F →+* F)
    (hf : ∀ x, f x = x ^ q) (Q : F[X]) (hQ : Q.natDegree < q) (h0 : (Q.map f).eval π = 0) :
    Q = 0 := by
  ext n
  rw [coeff_zero]
  by_cases hn : n < q
  swap
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [eval_map_eq_sum_coeff_pow_mul f hf Q hQ] at h0
  have h1 := valuation_term_le_valuation_sum V hπ (fun s => Q.coeff s) n hn
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · by_contra hc; exact pow_ne_zero q hc h
  · have hπ0 : π ≠ 0 := fun h' => Voc_unif_ne_zero V hπ (by rw [h', map_zero])
    exact absurd h (pow_ne_zero n hπ0)

end G
end PadicSections

end
