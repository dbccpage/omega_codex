import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.PairwiseDistances

noncomputable section

namespace PadicSections
namespace G
namespace DigitNearestInteger

open Finset

private def pa (q : ℕ) : Fin 3 → (Fin 3 → ℤ) :=
  ![![(q : ℤ) - 1, 0, (q : ℤ) - 1], ![0, (q : ℤ) - 1, (q : ℤ) - 1], ![0, (q : ℤ) - 1, (q : ℤ) - 1]]

private def pb (q : ℕ) : Fin 3 → (Fin 3 → ℤ) :=
  ![![0, 0, (q : ℤ) - 1], ![0, 0, (q : ℤ) - 1], ![0, (q : ℤ) - 1, 0]]

private lemma mem_zero (q : ℕ) (hq : 2 ≤ q) (u v : ℤ)
    (h : ![(0 : ℤ), u, v] ∈ ({![(0 : ℤ), 0, (q : ℤ) - 1], ![(0 : ℤ), (q : ℤ) - 1, 0],
      ![(0 : ℤ), (q : ℤ) - 1, (q : ℤ) - 1]} : Finset (Fin 3 → ℤ))) :
    ![(0 : ℤ), u, v] ∈ bg q := by
  simp only [bg, mem_biUnion, mem_range]
  exact ⟨0, by omega, by simpa using h⟩

private lemma mem_top (q : ℕ) (hq : 2 ≤ q) : ![(q : ℤ) - 1, 0, (q : ℤ) - 1] ∈ bg q := by
  simp only [bg, mem_biUnion, mem_range]
  refine ⟨q - 1, by omega, ?_⟩
  have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  rw [this]; simp

private lemma letterPair_fst_mem_background (q : ℕ) (hq : 2 ≤ q) (w : Fin 3) : pa q w ∈ bg q := by
  fin_cases w
  · exact mem_top q hq
  all_goals exact mem_zero q hq _ _ (by simp)

private lemma letterPair_snd_mem_background (q : ℕ) (hq : 2 ≤ q) (w : Fin 3) : pb q w ∈ bg q := by
  fin_cases w <;> exact mem_zero q hq _ _ (by simp)

private lemma sum_letterPair_fst_sub_sum_snd (q : ℕ) (θ : Fin 3 → ℝ) (w : Fin 3) :
    (∑ i, ((pa q w i : ℤ) : ℝ) * θ i) - (∑ i, ((pb q w i : ℤ) : ℝ) * θ i)
      = ((q : ℝ) - 1) * θ w := by
  fin_cases w <;> simp [pa, pb, Fin.sum_univ_three]

private lemma letterPair_injective (q : ℕ) (hq : 2 ≤ q) : Function.Injective fun w => (pa q w, pb q w) := by
  intro i j h
  have h0 := congrFun (congrArg Prod.fst h) 0
  have h2 := congrFun (congrArg Prod.snd h) 2
  fin_cases i <;> fin_cases j <;> simp [pa, pb] at h0 h2 ⊢ <;> omega

private lemma card_le (q : ℕ) : ((bg q).card : ℝ) ≤ 3 * q := by
  have h : (bg q).card ≤ 3 * q := by
    unfold bg
    refine (card_biUnion_le).trans ?_
    calc ∑ d ∈ range q, _ ≤ ∑ _d ∈ range q, 3 := sum_le_sum fun _ _ => card_le_three
      _ = 3 * q := by simp [mul_comm]
  exact_mod_cast h

private lemma card_pos (q : ℕ) (hq : 2 ≤ q) : 0 < (bg q).card :=
  Finset.card_pos.mpr ⟨_, mem_top q hq⟩

theorem d1_holds : D1 := by
  intro q hq θ
  set S := bg q with hS
  set x : (Fin 3 → ℤ) → ℝ := fun d => ∑ w, (d w : ℝ) * θ w with hx
  set z : (Fin 3 → ℤ) → ℂ := fun d => Complex.exp (2 * Real.pi * Complex.I * ((x d : ℝ) : ℂ))
    with hz
  set T := ∑ w, nd (((q : ℝ) - 1) * θ w) ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hN : (0 : ℝ) < S.card := by exact_mod_cast card_pos q hq
  have hN3 : (S.card : ℝ) ≤ 3 * q := card_le q
  have hz1 : ∀ d, ‖z d‖ = 1 := fun d => digitSums_norm_exp_two_pi_I_mul (x d)
  have hsh : sh q θ = (S.card : ℂ)⁻¹ * ∑ d ∈ S, z d := rfl
  have hlow : 16 * T ≤ ∑ a ∈ S, ∑ b ∈ S, ‖z a - z b‖ ^ 2 := by
    rw [← sum_product (f := fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) => ‖z p.1 - z p.2‖ ^ 2)]
    have hsub : (univ.image fun w => (pa q w, pb q w)) ⊆ S ×ˢ S := by
      intro p hp
      obtain ⟨w, -, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨letterPair_fst_mem_background q hq w, letterPair_snd_mem_background q hq w⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
    rw [sum_image fun i _ j _ h => letterPair_injective q hq h, hT, mul_sum]
    refine sum_le_sum fun w _ => ?_
    have h4 := digitSums_four_mul_dist_le_norm_exp_sub (x (pa q w)) (x (pb q w))
    rw [show x (pa q w) - x (pb q w) = ((q : ℝ) - 1) * θ w from sum_letterPair_fst_sub_sum_snd q θ w] at h4
    have h0 : 0 ≤ nd (((q : ℝ) - 1) * θ w) := abs_nonneg _
    nlinarith
  have hid := digitSums_sum_norm_sub_sq_eq S z
  simp only [hz1, one_pow, sum_const, nsmul_eq_mul, mul_one] at hid
  have hsq : ‖∑ d ∈ S, z d‖ ^ 2 ≤ (S.card : ℝ) ^ 2 - 8 * T := by nlinarith
  have hnorm : ‖sh q θ‖ ^ 2 = ‖∑ d ∈ S, z d‖ ^ 2 / (S.card : ℝ) ^ 2 := by
    rw [hsh, norm_mul, norm_inv, Complex.norm_natCast]; field_simp
  rw [hnorm, div_le_iff₀ (by positivity)]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have key : 8 / (9 * (q : ℝ) ^ 2) * T * (S.card : ℝ) ^ 2 ≤ 8 * T := by
    have hc2 : (S.card : ℝ) ^ 2 ≤ 9 * (q : ℝ) ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

end DigitNearestInteger
end G
end PadicSections
