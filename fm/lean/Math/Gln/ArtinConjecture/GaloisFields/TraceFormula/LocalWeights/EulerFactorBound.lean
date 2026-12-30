import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalPieces
set_option autoImplicit false
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitLocalValueScaling

def fac (q : ℝ) (a b : ℂ) : ℂ := 1 - a * conj b / (q : ℂ)

lemma fac_swap (q : ℝ) (a b : ℂ) : fac q b a = conj (fac q a b) := by
  simp [fac, map_sub, map_div₀, Complex.conj_ofReal, mul_comm]

lemma fac_mul_swap (q : ℝ) (a b : ℂ) : fac q a b * fac q b a = ((‖fac q a b‖ ^ 2 : ℝ) : ℂ) := by
  rw [fac_swap q a b, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma norm_quot_le (q ϑ : ℝ) (hq : 2 ≤ q) (hϑ : 0 ≤ ϑ) (a b : ℂ) (ha : ‖a‖ ≤ q ^ (1 / 2 - ϑ))
    (hb : ‖b‖ ≤ q ^ (1 / 2 - ϑ)) : ‖a * conj b / (q : ℂ)‖ ≤ (2 : ℝ) ^ (-2 * ϑ) := by
  have hq0 : 0 < q := by linarith
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have h1 : ‖a‖ * ‖b‖ ≤ q ^ (1 / 2 - ϑ) * q ^ (1 / 2 - ϑ) := mul_le_mul ha hb (norm_nonneg _) (by positivity)
  rw [← Real.rpow_add hq0] at h1
  have h2 : q ^ (-2 * ϑ) ≤ (2 : ℝ) ^ (-2 * ϑ) :=
    Real.rpow_le_rpow_of_nonpos (x := 2) (y := q) (z := -2 * ϑ) (by norm_num) hq (by linarith)
  rw [div_le_iff₀ hq0]
  calc ‖a‖ * ‖b‖ ≤ q ^ (1 / 2 - ϑ + (1 / 2 - ϑ)) := h1
    _ = q ^ (-2 * ϑ) * q := by rw [← Real.rpow_add_one hq0.ne']; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-2 * ϑ) * q := by gcongr

lemma fac_norm_bd (q ϑ : ℝ) (hq : 2 ≤ q) (hϑ : 0 ≤ ϑ) (a b : ℂ) (ha : ‖a‖ ≤ q ^ (1 / 2 - ϑ))
    (hb : ‖b‖ ≤ q ^ (1 / 2 - ϑ)) :
    1 - (2 : ℝ) ^ (-2 * ϑ) ≤ ‖fac q a b‖ ∧ ‖fac q a b‖ ≤ 1 + (2 : ℝ) ^ (-2 * ϑ) := by
  have h := norm_quot_le q ϑ hq hϑ a b ha hb
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (a * conj b / (q : ℂ))
    simp only [norm_one] at this
    unfold fac; linarith
  · have := norm_sub_le (1 : ℂ) (a * conj b / (q : ℂ))
    simp only [norm_one] at this
    unfold fac; linarith

lemma r_le_one (ϑ : ℝ) (hϑ : 0 ≤ ϑ) : (2 : ℝ) ^ (-2 * ϑ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

lemma inner_bd (q ϑ : ℝ) (hq : 2 ≤ q) (hϑ : 0 ≤ ϑ) (a : ℂ) (ha : ‖a‖ ≤ q ^ (1 / 2 - ϑ)) :
    ∀ β : Multiset ℂ, (∀ b ∈ β, ‖b‖ ≤ q ^ (1 / 2 - ϑ)) →
      ∃ x : ℝ, (β.map fun b => fac q a b * fac q b a).prod = (x : ℂ) ∧
        (1 - (2 : ℝ) ^ (-2 * ϑ)) ^ (2 * Multiset.card β) ≤ x ∧ x ≤ (1 + (2 : ℝ) ^ (-2 * ϑ)) ^ (2 * Multiset.card β) := by
  have hr := r_le_one ϑ hϑ
  intro β
  induction β using Multiset.induction_on with
  | empty => intro _; exact ⟨1, by simp, by simp, by simp⟩
  | cons b β ih =>
    intro hβ
    obtain ⟨x, hx, hx1, hx2⟩ := ih fun c hc => hβ c (Multiset.mem_cons_of_mem hc)
    obtain ⟨f1, f2⟩ := fac_norm_bd q ϑ hq hϑ a b ha (hβ b (Multiset.mem_cons_self _ _))
    refine ⟨‖fac q a b‖ ^ 2 * x, ?_, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, hx, fac_mul_swap]; push_cast; ring
    · rw [Multiset.card_cons, show 2 * (Multiset.card β + 1) = 2 + 2 * Multiset.card β by ring, pow_add]
      have h0 : 0 ≤ 1 - (2 : ℝ) ^ (-2 * ϑ) := by linarith
      apply mul_le_mul _ hx1 (pow_nonneg h0 _) (by positivity)
      exact pow_le_pow_left₀ h0 f1 2
    · rw [Multiset.card_cons, show 2 * (Multiset.card β + 1) = 2 + 2 * Multiset.card β by ring, pow_add]
      have h0 : 0 ≤ 1 - (2 : ℝ) ^ (-2 * ϑ) := by linarith
      have hx0 : 0 ≤ x := le_trans (pow_nonneg h0 _) hx1
      apply mul_le_mul _ hx2 hx0 (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) f2 2

end ArtinGaloisProofs.SplitLocalValueScaling

namespace ArtinGaloisProofs.SplitLocalValueScaling

lemma eulerFactorProduct_cons (q : ℝ) (a : ℂ) (α : Multiset ℂ) : ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.rhoP q (a ::ₘ α) =
    fac q a a * (α.map fun b => fac q a b * fac q b a).prod * ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.rhoP q α := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.rhoP
  rw [Multiset.cons_product, Multiset.product_cons]
  simp [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.prod_map_mul, fac]
  ring

lemma fac_diag (q ϑ : ℝ) (hq : 2 ≤ q) (hϑ : 0 ≤ ϑ) (a : ℂ) (ha : ‖a‖ ≤ q ^ (1 / 2 - ϑ)) :
    ∃ y : ℝ, fac q a a = (y : ℂ) ∧ 1 - (2 : ℝ) ^ (-2 * ϑ) ≤ y ∧ y ≤ 1 + (2 : ℝ) ^ (-2 * ϑ) := by
  have hq0 : 0 < q := by linarith
  have h := norm_quot_le q ϑ hq hϑ a a ha ha
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hq0.le] at h
  have hr0 : 0 ≤ (2 : ℝ) ^ (-2 * ϑ) := by positivity
  refine ⟨1 - ‖a‖ * ‖a‖ / q, ?_, by linarith, ?_⟩
  · unfold fac; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  · have : 0 ≤ ‖a‖ * ‖a‖ / q := by positivity
    linarith

lemma eulerFactorProduct_real_bounds (q ϑ : ℝ) (hq : 2 ≤ q) (hϑ : 0 ≤ ϑ) :
    ∀ α : Multiset ℂ, (∀ a ∈ α, ‖a‖ ≤ q ^ (1 / 2 - ϑ)) →
      ∃ x : ℝ, ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.rhoP q α = (x : ℂ) ∧
        (1 - (2 : ℝ) ^ (-2 * ϑ)) ^ (Multiset.card α ^ 2) ≤ x ∧ x ≤ (1 + (2 : ℝ) ^ (-2 * ϑ)) ^ (Multiset.card α ^ 2) := by
  have hr := r_le_one ϑ hϑ
  have h0 : 0 ≤ 1 - (2 : ℝ) ^ (-2 * ϑ) := by linarith
  intro α
  induction α using Multiset.induction_on with
  | empty => intro _; exact ⟨1, by simp [ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.rhoP], by simp, by simp⟩
  | cons a α ih =>
    intro hα
    have ha := hα a (Multiset.mem_cons_self _ _)
    have hα' : ∀ b ∈ α, ‖b‖ ≤ q ^ (1 / 2 - ϑ) := fun b hb => hα b (Multiset.mem_cons_of_mem hb)
    obtain ⟨x, hx, hx1, hx2⟩ := ih hα'
    obtain ⟨y, hy, hy1, hy2⟩ := fac_diag q ϑ hq hϑ a ha
    obtain ⟨z, hz, hz1, hz2⟩ := inner_bd q ϑ hq hϑ a ha α hα'
    have hy0 : 0 ≤ y := le_trans h0 hy1
    have hz0 : 0 ≤ z := le_trans (pow_nonneg h0 _) hz1
    have hx0 : 0 ≤ x := le_trans (pow_nonneg h0 _) hx1
    refine ⟨y * z * x, ?_, ?_, ?_⟩
    · rw [eulerFactorProduct_cons, hy, hz, hx]; push_cast; ring
    · rw [Multiset.card_cons, show (Multiset.card α + 1) ^ 2 = 1 + 2 * Multiset.card α + Multiset.card α ^ 2 by ring,
        pow_add, pow_add, pow_one]
      exact mul_le_mul (mul_le_mul hy1 hz1 (pow_nonneg h0 _) hy0) hx1 (pow_nonneg h0 _) (mul_nonneg hy0 hz0)
    · rw [Multiset.card_cons, show (Multiset.card α + 1) ^ 2 = 1 + 2 * Multiset.card α + Multiset.card α ^ 2 by ring,
        pow_add, pow_add, pow_one]
      exact mul_le_mul (mul_le_mul hy2 hz2 hz0 (by positivity)) hx2 hx0 (by positivity)

theorem rhoBd_holds : ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.RhoBd := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.RhoBd
  intro N
  set ϑ : ℝ := 1 / ((N : ℝ) ^ 2 + 1) with hϑdef
  have hϑ : 0 < ϑ := by positivity
  set r : ℝ := (2 : ℝ) ^ (-2 * ϑ) with hrdef
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ r := by positivity
  have hA : 0 < (1 - r) ^ (N ^ 2) := pow_pos (by linarith) _
  have hA1 : (1 - r) ^ (N ^ 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hB1 : 1 ≤ (1 + r) ^ (N ^ 2) := one_le_pow₀ (by linarith)
  refine ⟨((1 - r) ^ (N ^ 2))⁻¹ * (1 + r) ^ (N ^ 2), by positivity, ?_⟩
  intro q α hq hN hα
  obtain ⟨x, hx, hx1, hx2⟩ := eulerFactorProduct_real_bounds q ϑ hq hϑ.le α hα
  rw [hN, ← hrdef] at hx1 hx2
  rw [hx]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  constructor
  · rw [mul_inv, inv_inv]
    calc (1 - r) ^ (N ^ 2) * ((1 + r) ^ (N ^ 2))⁻¹ ≤ (1 - r) ^ (N ^ 2) * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hB1
      _ ≤ x := by rw [mul_one]; exact hx1
  · calc x ≤ (1 + r) ^ (N ^ 2) := hx2
      _ = 1 * (1 + r) ^ (N ^ 2) := (one_mul _).symm
      _ ≤ ((1 - r) ^ (N ^ 2))⁻¹ * (1 + r) ^ (N ^ 2) := by
          gcongr; exact (one_le_inv₀ hA).2 hA1

end ArtinGaloisProofs.SplitLocalValueScaling
