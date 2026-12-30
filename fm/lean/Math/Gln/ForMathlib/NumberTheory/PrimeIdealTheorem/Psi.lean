import Gln.ForMathlib.NumberTheory.PrimeIdealTheorem.Nonvanishing
import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.ZeroFree
import Gln.ForMathlib.NumberTheory.Perron.Abstract

open NumberField Finset Filter Complex

namespace Science.PrimeIdealTheorem

open Science.HeckeCharacters
open Science.HeckeL Science.Nagell Science.ZeroFreeRegion

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : Ideal (𝓞 K) →*₀ ℂ}

private theorem eq_zero_or_principal_eq_one (h : ∀ a, ¬ IsCoprime a q → χ a = 0) (a : Ideal (𝓞 K)) :
    χ a = 0 ∧ 0 ≤ (principal q a).re ∨ principal q a = 1 := by
  by_cases h1 : a ≠ ⊥ ∧ IsCoprime a q
  · exact .inr (principal_apply h1.1 h1.2)
  · refine .inl ⟨?_, by rw [principal_eq_norm (isRayClassCharacter_principal q), ofReal_re]; exact norm_nonneg _⟩
    rcases eq_or_ne a ⊥ with rfl | h0
    · exact _root_.map_zero χ
    · exact h a fun h2 => h1 ⟨h0, h2⟩

theorem norm_mangoldtCoeff_le_re (h : ∀ a, ‖χ a‖ ≤ 1) (h' : ∀ a, ¬ IsCoprime a q → χ a = 0) (n : ℕ) :
    ‖mangoldtCoeff χ n‖ ≤ (mangoldtCoeff (principal q) n).re := by
  rw [mangoldtCoeff_eq_sum, mangoldtCoeff_eq_sum, re_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (idealMangoldt_nonneg a), re_mul_ofReal]
  refine mul_le_mul_of_nonneg_right ?_ (idealMangoldt_nonneg a)
  rcases eq_zero_or_principal_eq_one h' a with ⟨e, e'⟩ | e
  · rwa [e, norm_zero]
  · rw [e]; exact h a

theorem mangoldtCoeff_im (h : χ * χ = principal q) (n : ℕ) : (mangoldtCoeff χ n).im = 0 := by
  rw [mangoldtCoeff_eq_sum, im_sum]
  refine sum_eq_zero fun a _ => ?_
  rcases char_eq_of_mul_self h a with e | e | e <;> simp [e]

theorem principal_mul_self (q : Ideal (𝓞 K)) : principal q * principal q = principal q :=
  (eq_principal_iff (isRayClassCharacter_mul_self (isRayClassCharacter_principal q))).2 fun a h0 h1 => by
    change principal q a * principal q a = 1
    rw [(eq_principal_iff (isRayClassCharacter_principal q)).1 rfl a h0 h1, one_mul]

theorem three_four_one (h : ∀ a, ‖χ a‖ ≤ 1) (h' : ∀ a, ¬ IsCoprime a q → χ a = 0) (n : ℕ) (t : ℝ) :
    0 ≤ (3 * mangoldtCoeff (principal q) n + 4 * mangoldtCoeff χ n * (n : ℂ) ^ (-(t * I)) +
      mangoldtCoeff (χ * χ) n * (n : ℂ) ^ (-(2 * t * I))).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mangoldtCoeff_zero]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  set w := (n : ℂ) ^ (-(t * I)) with hw
  have hw2 : (n : ℂ) ^ (-(2 * t * I)) = w * w := by
    rw [hw, ← cpow_add _ _ hn']; congr 1; ring
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
  rw [hw2, mangoldtCoeff_eq_sum, mangoldtCoeff_eq_sum, mangoldtCoeff_eq_sum, mul_sum, mul_sum, sum_mul, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib, re_sum]
  refine sum_nonneg fun a _ => ?_
  have e : 3 * (principal q a * (idealMangoldt a : ℂ)) + 4 * (χ a * (idealMangoldt a : ℂ)) * w +
      (χ * χ) a * (idealMangoldt a : ℂ) * (w * w) =
      (idealMangoldt a : ℂ) * (3 * principal q a + 4 * (χ a * w) + (χ a * w) * (χ a * w)) := by
    change _ + χ a * χ a * _ * _ = _
    ring
  rw [e, re_ofReal_mul]
  refine mul_nonneg (idealMangoldt_nonneg a) ?_
  rcases eq_zero_or_principal_eq_one h' a with ⟨e, e'⟩ | e
  · simpa [e] using e'
  have h1 : ‖χ a * w‖ ≤ 1 := by rw [norm_mul, hw1, mul_one]; exact h a
  generalize χ a * w = z at h1
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    rw [Complex.sq_norm, normSq_apply] at this
    nlinarith
  simp [e]
  nlinarith [sq_nonneg (z.re + 1)]

private theorem zeroFree_of_ne_zero {c : ℝ} {E : ℂ → ℂ} (hc : 0 < c) (h1 : E 1 ≠ 0)
    (h : ZeroFree c 1 E ∨ ∃ β : ℝ, β ≤ 1 ∧ ExceptionalZero c 1 E β) : ∃ c' : ℝ, 0 < c' ∧ ZeroFree c' 1 E := by
  rcases h with h | ⟨β, hβ, h⟩
  · exact ⟨c, hc, h⟩
  · obtain ⟨c', h2, -, h3⟩ := h.exists_zeroFree hc le_rfl (hβ.lt_of_ne (by rintro rfl; exact h1 h.zero))
    exact ⟨c', h2, h3⟩

theorem exists_zeroFree_heckeE (hq : q ≠ ⊥) : ∃ c : ℝ, 0 < c ∧ ZeroFree c 1 (heckeE (principal q)) := by
  have hp := isRayClassCharacter_principal q
  obtain ⟨A, h0⟩ := (isLFunction_heckeE hq hp).exists
  obtain ⟨c, hc, -, H⟩ := exists_zeroFree_or_exceptional A (Module.finrank ℚ K) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨κ, hκ, e⟩ := heckeE_principal_one hq
  have hb := norm_mangoldtCoeff_le_re (HeckeL.norm_le_one hp) hp.eq_zero
  refine zeroFree_of_ne_zero hc (by rw [e]; exact_mod_cast hκ.ne') (H _ _ _ _ _ _ _ h0 h0
    (mangoldtCoeff_im (principal_mul_self q)) (mangoldtCoeff_im (principal_mul_self q))
    hb (Or.inr fun n => (norm_nonneg _).trans (hb n)))

theorem exists_zeroFree_heckeL (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) (hχ : χ ≠ principal q) :
    ∃ c : ℝ, 0 < c ∧ ZeroFree c 1 (heckeL χ) := by
  have hp := isRayClassCharacter_principal q
  by_cases h2 : χ * χ = principal q
  · obtain ⟨A, h0, h1⟩ := ((isLFunction_heckeE hq hp).and (isLFunction_heckeL hq h hχ)).exists
    obtain ⟨c, hc, -, H⟩ := exists_zeroFree_or_exceptional A (Module.finrank ℚ K) (by norm_num : (1 / 2 : ℝ) < 1)
    exact zeroFree_of_ne_zero hc (heckeL_one_ne_zero_of_mul_self hq h hχ h2) (H _ _ _ _ _ _ _ h0 h1
      (mangoldtCoeff_im (principal_mul_self q)) (mangoldtCoeff_im h2)
      (norm_mangoldtCoeff_le_re (HeckeL.norm_le_one h) h.eq_zero) (Or.inl rfl))
  · obtain ⟨A, ⟨h0, h1⟩, h3⟩ := (((isLFunction_heckeE hq hp).and (isLFunction_heckeL hq h hχ)).and
      (isLFunction_heckeL hq (isRayClassCharacter_mul_self h) h2)).exists
    obtain ⟨c, hc, -, H⟩ := exists_zeroFree_of_three_four_one A (Module.finrank ℚ K)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨c, hc, H _ _ _ _ _ _ _ _ h0 h1 h3 (three_four_one (HeckeL.norm_le_one h) h.eq_zero)⟩

theorem heckeL_ne_zero (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) (hχ : χ ≠ principal q) {s : ℂ}
    (hs : 1 ≤ s.re) : heckeL χ s ≠ 0 := by
  obtain ⟨c, hc, H⟩ := exists_zeroFree_heckeL hq h hχ
  exact H s (mem_region_of_one_le hc.le le_rfl hs)

open scoped Classical in
theorem sum_mangoldtCoeff (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) : ∃ c C : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtCoeff χ n - (if χ = principal q then 1 else 0) * (x : ℂ)‖ ≤
      C * x * Real.exp (-c * √(Real.log x)) := by
  split_ifs with hχ
  · subst hχ
    obtain ⟨A, h0⟩ := (isLFunction_heckeE hq h).exists
    obtain ⟨c₀, hc₀, H₀⟩ := exists_zeroFree_heckeE hq
    obtain ⟨c, C, hc, -, H⟩ := Perron.norm_sum_sub_le_of_zeroFree A (Module.finrank ℚ K) 0
      (by norm_num : (1 / 2 : ℝ) < 1) hc₀
    exact ⟨c, C, hc, fun x hx => by simpa using H _ _ _ _ h0 H₀ x x hx (by simp) (by linarith) le_rfl⟩
  · obtain ⟨A, h0⟩ := (isLFunction_heckeL hq h hχ).exists
    obtain ⟨c₀, hc₀, H₀⟩ := exists_zeroFree_heckeL hq h hχ
    obtain ⟨c, C, hc, -, H⟩ := Perron.norm_sum_sub_le_of_zeroFree A (Module.finrank ℚ K) 0
      (by norm_num : (1 / 2 : ℝ) < 1) hc₀
    exact ⟨c, C, hc, fun x hx => by simpa using H _ _ _ _ h0 H₀ x x hx (by simp) (by linarith) le_rfl⟩

end Science.PrimeIdealTheorem
