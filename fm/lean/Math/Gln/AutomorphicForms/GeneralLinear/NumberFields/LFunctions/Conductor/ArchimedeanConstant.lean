import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.ShiftsExponents

open Complex
open scoped ComplexConjugate Real

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.SelbergMembership_gam
namespace Arch

theorem cos_eq (x : ℂ) : cos (π * x / 2) = exp (-(π * I / 2) * x) * (1 + exp (π * I * x)) / 2 := by
  rw [mul_add, ← exp_add, cos, add_comm]; ring_nf

theorem sin_eq (x : ℂ) : I⁻¹ * sin (π * x / 2) = exp (-(π * I / 2) * x) * (1 - exp (π * I * x)) / 2 := by
  rw [mul_sub, ← exp_add, sin]; field_simp; ring_nf

theorem ne {x : ℂ} (h : 0 < x.re) (n : ℕ) : x ≠ -n := fun e => by
  rw [e] at h; simp at h; linarith [n.cast_nonneg (α := ℝ)]

theorem one (i : ℤ) {x : ℂ} (h : 0 < x.re) : iL ℝ (i, x) ≠ 0 ∧
    iR ℝ (i, x) = iL ℝ (i, x) * (Gammaℝ (x + 1) * Gammaℝ x) * (exp (-(π * I / 2) * x) * (1 + (-1) ^ wt ℝ i * exp (π * I * x)) / 2) := by
  refine ⟨by simpa [iL, dd1] using Gammaℝ_ne_zero_of_re_pos (by simp; positivity), ?_⟩
  obtain ⟨w, w'⟩ | ⟨w, w'⟩ : wt ℝ i = 0 ∧ wt ℝ (-i) = 0 ∨ wt ℝ i = 1 ∧ wt ℝ (-i) = 1 := by simp only [wt, dd1, ite_true]; omega
  · simp only [iR, iL, dd1, w, w', ite_true, Nat.cast_zero, add_zero, inv_Gammaℝ_one_sub (ne h), ← Gammaℝ_mul_Gammaℝ_add_one, cos_eq]; simp; ring
  · simp only [iR, iL, dd1, w, w', ite_true, Nat.cast_one, show 1 - x + 1 = 2 - x by ring, inv_Gammaℝ_two_sub (ne h), ← Gammaℝ_mul_Gammaℝ_add_one, zpow_neg_one, pow_one, neg_one_mul,
      ← sub_eq_add_neg, ← sin_eq]; ring

theorem two {s m : ℂ} (h : 0 < (s + m).re) (h' : 0 < (s - conj m).re) : conj (Gammaℝ (1 - conj s + m))⁻¹ =
    (Gammaℝ (s + m))⁻¹ * (Gammaℝ (s + m) * Gammaℝ (s - conj m + 1)) * (exp (-(π * I / 2) * (s - conj m)) * (1 + exp (π * I * (s - conj m))) / 2) := by
  have c (x : ℂ) : conj (Gammaℝ x) = Gammaℝ (conj x) := by
    rw [Gammaℝ, Gammaℝ, map_mul, ← Gamma_conj, cpow_def_of_ne_zero (by simp), cpow_def_of_ne_zero (by simp), ← ofReal_log Real.pi_pos.le, ← exp_conj]; simp [map_ofNat]
  have := Gammaℝ_ne_zero_of_re_pos h
  have := Gammaℝ_ne_zero_of_re_pos h'
  rw [map_inv₀, c, show conj (1 - conj s + m) = 1 - (s - conj m) by simp; ring, inv_Gammaℝ_one_sub (ne h'), ← Gammaℝ_mul_Gammaℝ_add_one, cos_eq]
  field_simp

theorem ends {A B : Multiset ℂ} {a b : ℂ} (n : A.card = B.card) (h : ∀ W ≠ 0, a * (A.map (1 + · * W)).prod = b * (B.map (1 + · * W)).prod) : a = b ∧ a * A.prod = b * B.prod := by
  have d {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (e : ∀ W ≠ 0, f W = g W) : f 0 = g 0 := congrFun (hf.ext_on (dense_compl_singleton 0) hg e) 0
  have c (A : Multiset ℂ) (a : ℂ) : (Continuous fun W => a * (A.map (1 + · * W)).prod) ∧ Continuous fun W => a * (A.map (W + ·)).prod := by
    constructor <;> exact (continuous_multiset_prod _ fun _ _ => by fun_prop).const_mul _
  have r (A : Multiset ℂ) {W : ℂ} (e : W ≠ 0) : (A.map (W + ·)).prod = W ^ A.card * (A.map (1 + · * W⁻¹)).prod := by
    rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]; congr 2; ext; field_simp
  exact ⟨by simpa using d (c A a).1 (c B b).1 h, by simpa using d (c A a).2 (c B b).2 fun W e => by rw [r _ e, r _ e, mul_left_comm, h _ (inv_ne_zero e), n, mul_left_comm]⟩
end Arch
open Arch

theorem s_arch : St_arch := fun L μ c hc n h => by
  have M := Link.Y.s_rat L μ c hc n h
  have pe {α : Type} (A : Multiset α) (f : α → ℂ) (t : ℂ) : (A.map fun z => exp (t * f z)).prod = exp (t * (A.map f).sum) := by
    rw [← Multiset.sum_map_mul_left, exp_multiset_sum, Multiset.map_map]; rfl
  obtain ⟨e1, e2⟩ := ends (A := L.map fun x => (-1) ^ wt ℝ x.1 * exp (π * I * x.2)) (B := μ.map fun m => exp (-(π * I) * conj m))
    (a := (L.map fun x => exp (-(π * I / 2) * x.2)).prod) (b := c * (μ.map fun m => exp (π * I / 2 * conj m)).prod) (by simp [n]) fun W hW => by
    obtain ⟨N, hN⟩ := exists_nat_gt (((L.map Prod.snd + μ).map fun z => ‖z‖).sum - (log W / (π * I)).re)
    set s := log W / (π * I) + 2 * N with hs
    have b (z) (m : z ∈ L.map Prod.snd + μ) : 0 < (s + z).re ∧ 0 < (s - conj z).re := by
      have := Multiset.single_le_sum (by simp only [Multiset.forall_mem_map_iff]; exact fun _ _ => norm_nonneg _) _ (Multiset.mem_map_of_mem (‖·‖) m)
      have := abs_le.1 (abs_re_le_norm z)
      have : s.re = (log W / (π * I)).re + 2 * N := by simp [hs]
      simp only [add_re, sub_re, conj_re]
      constructor <;> linarith [N.cast_nonneg (α := ℝ)]
    have bL (x) (m : x ∈ L) := one x.1 (b _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ m)))).1
    have bμ (x) (m : x ∈ μ) := b _ (Multiset.mem_add.2 (.inr m))
    have w : exp (π * I * s) = W := by
      rw [hs, mul_add, mul_div_cancel₀ _ (by simp), exp_add, exp_log hW, show π * I * (2 * N) = N * (2 * π * I) by ring, exp_nat_mul_two_pi_mul_I, mul_one]
    have G := congrArg (fun A => (A.map fun w => Gammaℝ (s + 2 - w)).prod) M
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp, show ∀ z, s + 2 - (1 - z) = s + z + 1 by intro; ring, show ∀ z, s + 2 - (2 - z) = s + z by intro; ring,
      show ∀ z, s + 2 - (1 + z) = s - z + 1 by intro; ring] at G
    have h := h s
    rw [GaussianGammaProductRight, ig, ig, map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl fun x m => congrArg _ (bL x m).2, Multiset.map_congr (s := μ) (f := _ ∘ _) rfl fun x m => two (bμ x m).1 (bμ x m).2] at h
    simp only [GaussianGammaProductLeft, mul_add (π * I), mul_sub (π * I), mul_add (-(π * I * 2⁻¹)), mul_sub (-(π * I * 2⁻¹)), sub_eq_add_neg (_ * s), exp_add, w, div_eq_mul_inv _ (2 : ℂ), Multiset.prod_map_mul, Multiset.map_const', n, G] at h
    have z {α : Type} {A : Multiset α} {f : α → ℂ} (e : ∀ x ∈ A, f x ≠ 0) : (A.map f).prod ≠ 0 := Multiset.prod_ne_zero fun m => let ⟨x, m, e'⟩ := Multiset.mem_map.1 m; e x m e'
    have g (x) (m : x ∈ μ) := Gammaℝ_ne_zero_of_re_pos (bμ x m).1
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (z (A := L) fun x _ => exp_ne_zero ((s + x.2) ^ 2)) (z fun x m => (bL x m).1)) (mul_ne_zero (z g) (z fun x m => inv_ne_zero (g x m))))
      (mul_ne_zero (z (A := μ) fun x m => Gammaℝ_ne_zero_of_re_pos (s := s - conj x + 1) (by have := (bμ x m).2; simp at this ⊢; linarith))
        (pow_ne_zero L.card (mul_ne_zero (exp_ne_zero (-(π * I * 2⁻¹ * s))) (inv_ne_zero (two_ne_zero' ℂ)))))) ?_
    simp only [Multiset.map_map, Function.comp, mul_comm W, div_eq_mul_inv, neg_mul, neg_neg, mul_assoc ((-1 : ℂ) ^ _), Multiset.prod_replicate, mul_pow] at h ⊢
    linear_combination h
  have S := congrArg Multiset.sum M
  simp only [Multiset.sum_add, sub_eq_add_neg, Multiset.sum_map_add, Multiset.sum_map_neg', Multiset.map_const', Multiset.card_map, n, Multiset.map_id'] at S
  have sg : (L.map fun x => (-1 : ℂ) ^ wt ℝ x.1).prod ^ 2 = 1 := by simp [← Multiset.prod_map_pow, ← pow_mul]
  simp only [pe, Multiset.prod_map_mul, ← map_multiset_sum] at e1 e2 S
  have A : (L.map fun x => x.2).sum = μ.sum.re - conj μ.sum := by rw [re_eq_add_conj]; linear_combination (-1 / 2) * S
  rw [← e1, mul_right_inj' (exp_ne_zero _), A] at e2
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (show exp (μ.sum.re * (2 * π * I)) = 1 by
    have := congrArg (· ^ 2) e2
    simp only [mul_pow, sg, one_mul, ← exp_nat_mul] at this
    rw [← exp_eq_exp_iff_exp_sub_eq_one.1 this]; congr 1; push_cast; ring)
  have hk := mul_right_cancel₀ two_pi_I_ne_zero hk
  refine ⟨k, by exact_mod_cast hk, mul_right_cancel₀ (exp_ne_zero _) (e1.symm.trans ?_)⟩
  nth_rw 2 [← exp_pi_div_two_mul_I]
  rw [A, hk, ← exp_int_mul, ← exp_add]; congr 1; push_cast; ring

end GeneralLinearForms.EpsilonFactors₂
