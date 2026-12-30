import Mathlib

namespace PadicSections
namespace G
namespace Hzk

theorem exists_linear_form_ne_of_span_sub_eq_top {I : Type} [Fintype I] (Sl : Finset (I → ℕ))
    (hsp : Submodule.span ℚ {v : I → ℚ | ∃ d ∈ Sl, ∃ d' ∈ Sl, v = fun i => ((d i : ℚ) - d' i)} = ⊤)
    (l : I → ℤ) (hl : l ≠ 0) :
    ∃ d ∈ Sl, ∃ d' ∈ Sl, ∑ i, l i * (d i : ℤ) ≠ ∑ i, l i * (d' i : ℤ) := by
  classical
  by_contra h
  push Not at h
  let φ : (I → ℚ) →ₗ[ℚ] ℚ := ∑ i, (l i : ℚ) • LinearMap.proj i
  have hφ : ∀ v, φ v = ∑ i, (l i : ℚ) * v i := by intro v; simp [φ]
  have hle : Submodule.span ℚ {v : I → ℚ | ∃ d ∈ Sl, ∃ d' ∈ Sl, v = fun i => ((d i : ℚ) - d' i)}
      ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro v ⟨d, hd, d', hd', rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    have h1 := h d hd d' hd'
    have h2 : ((∑ i, l i * (d i : ℤ) : ℤ) : ℚ) = ((∑ i, l i * (d' i : ℤ) : ℤ) : ℚ) := by rw [h1]
    push_cast at h2
    simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_self]
  rw [hsp] at hle
  apply hl
  funext i
  have hm := hle (Submodule.mem_top (x := Pi.single i 1))
  rw [LinearMap.mem_ker, hφ] at hm
  simp [Pi.single_apply] at hm
  simpa using hm

theorem abs_linear_form_le_of_digit_lt {I : Type} [Fintype I] (q : ℕ) (l : I → ℤ) (d : I → ℕ) (hd : ∀ i, d i < q) :
    |∑ i, l i * (d i : ℤ)| ≤ (∑ i, |l i|) * ((q : ℤ) - 1) := by
  calc |∑ i, l i * (d i : ℤ)| ≤ ∑ i, |l i * (d i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |l i| * ((q : ℤ) - 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d i : ℤ))]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have := hd i
        omega
    _ = (∑ i, |l i|) * ((q : ℤ) - 1) := (Finset.sum_mul _ _ _).symm

theorem isInfix_of_mem_list_blocks {α β : Type} (f : α → List β) :
    ∀ (L : List α) (x : α), x ∈ L → f x <:+: L.flatMap f
  | [], x, h => absurd h List.not_mem_nil
  | a :: L, x, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact (List.prefix_append _ _).isInfix
    · exact (isInfix_of_mem_list_blocks f L x h).trans (List.suffix_append _ _).isInfix

theorem getD_apply_lt_of_digit_lt {I : Type} (q : ℕ) (hq : 0 < q) (Sl : Finset (I → ℕ))
    (hSl : ∀ d ∈ Sl, ∀ i, d i < q) (w : List (I → ℕ)) (hw : ∀ d ∈ w, d ∈ Sl) (j : ℕ) (i : I) :
    (w.getD j 0) i < q := by
  rw [List.getD_eq_getElem?_getD]
  cases h : w[j]? with
  | none => simpa using hq
  | some x => simpa using hSl x (hw x (List.mem_of_getElem? h)) i

theorem getD_append_replicate_cons_replicate {J : Type} (M : ℕ) (d d' z : J) (s1 t1 : List J) :
    (∀ j < M, (s1 ++ (List.replicate M d ++ d' :: List.replicate M d) ++ t1).getD
        (s1.length + j) z = d) ∧
    (s1 ++ (List.replicate M d ++ d' :: List.replicate M d) ++ t1).getD (s1.length + M) z = d' ∧
    (∀ j < M, (s1 ++ (List.replicate M d ++ d' :: List.replicate M d) ++ t1).getD
        (s1.length + M + 1 + j) z = d) := by
  set u := List.replicate M d ++ d' :: List.replicate M d with hu
  have hlen : u.length = 2 * M + 1 := by simp [hu]; omega
  have hmid : ∀ j < u.length, (s1 ++ u ++ t1).getD (s1.length + j) z = u.getD j z := by
    intro j hj
    rw [List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by omega)]
    congr 1; omega
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [hmid j (by omega), hu, List.getD_append _ _ _ _ (by simp; omega),
]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]
  · rw [hmid M (by omega), hu, List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [show s1.length + M + 1 + j = s1.length + (M + 1 + j) by omega, hmid _ (by omega), hu,
      List.getD_append_right _ _ _ _ (by simp; omega)]
    rw [show M + 1 + j - (List.replicate M d).length = j + 1 by simp; omega,
      List.getD_cons_succ]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]

end Hzk
end G
end PadicSections
