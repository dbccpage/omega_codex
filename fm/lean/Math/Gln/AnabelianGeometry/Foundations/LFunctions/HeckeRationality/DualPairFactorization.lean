import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.UltrametricRoots
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.DualPolynomial

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem C_mul_X_sub_C_eq_C_neg_mul_one_sub_C_div_mul_X {F : Type*} [Field F] {q b : F} (hb : b ≠ 0) :
    C q * X - C b = C (-b) * (1 - C (q / b) * X) := by
  rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
  have : -b * (q / b) = -q := by field_simp
  rw [this]
  simp only [C_neg]
  ring

theorem exists_dual_factorization_of_coeff_symm {F : Type*} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [Infinite F] {P Q : F[X]} {c : ℕ} {q κ : F} (hq : ‖q‖ = 1) (hP0 : P.coeff 0 = 1)
    (hQ0 : Q.coeff 0 = 1) (hPc : ∀ i, ‖P.coeff i‖ ≤ 1) (hQc : ∀ i, ‖Q.coeff i‖ ≤ 1)
    (hd : P.natDegree ≤ c) (hdQ : Q.natDegree ≤ c)
    (hQ : ∀ i ≤ c, Q.coeff i = κ * q ^ i * P.coeff (c - i)) :
    ∃ B : Multiset F, B.card = c ∧ (∀ b ∈ B, ‖b‖ = 1) ∧
      P = (B.map fun b => 1 - C b * X).prod ∧
      Q = ((B.map fun b => q / b).map fun b => 1 - C b * X).prod ∧
      κ * (B.map fun b => -b).prod = 1 := by
  have hq0 : q ≠ 0 := by
    intro h; rw [h, norm_zero] at hq; exact zero_ne_one hq
  have hPc0 : P.coeff c ≠ 0 := by
    intro h
    have := hQ 0 (Nat.zero_le _)
    rw [hQ0, pow_zero, mul_one, Nat.sub_zero, h, mul_zero] at this
    exact one_ne_zero this
  have hdeg : P.natDegree = c := le_antisymm hd (le_natDegree_of_ne_zero hPc0)
  obtain ⟨hfac, hcard, hnz⟩ := reciprocalRoots_factor hP0
  set B := P.roots.map (·⁻¹) with hBdef
  have hB : B.card = c := by rw [hcard, hdeg]
  have hBnz : ∀ b ∈ B, b ≠ 0 := by
    intro b hb
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb
    exact inv_ne_zero (hnz r hr)
  have hdual := dual_polynomial_eq_C_mul_prod_C_mul_X_sub_C hfac hB hd hdQ hq0 hQ
  have hm : (B.map fun b => C q * X - C b) = B.map fun b => C (-b) * (1 - C (q / b) * X) :=
    Multiset.map_congr rfl fun b hb => C_mul_X_sub_C_eq_C_neg_mul_one_sub_C_div_mul_X (hBnz b hb)
  have hcp : (B.map fun b => (C : F →+* F[X]) (-b)).prod = C ((B.map fun b => -b).prod) :=
    Multiset.prod_hom' B (C : F →+* F[X]) fun b => -b
  rw [hm, Multiset.prod_map_mul] at hdual
  rw [hcp, ← mul_assoc, ← C_mul] at hdual
  set Q' := (B.map fun b => 1 - C (q / b) * X).prod with hQ'
  have hQ'' : Q' = ((B.map fun b => q / b).map fun b => 1 - C b * X).prod := by
    rw [hQ']; exact congrArg Multiset.prod (Multiset.map_map (fun b : F => 1 - C b * X) (fun b : F => q / b) B).symm
  have hk : κ * (B.map fun b => -b).prod = 1 := by
    have := congrArg (eval 0) hdual
    rw [eval_mul, eval_C, hQ'', eval_zero_prod_one_sub_C_mul_X, mul_one, ← coeff_zero_eq_eval_zero, hQ0] at this
    exact this.symm
  rw [hk, C_1, one_mul] at hdual
  refine ⟨B, hB, fun b hb => ?_, hfac, hdual.trans hQ'', hk⟩
  apply le_antisymm
  · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb
    have h1 := one_le_norm_root_of_coeff_zero_eq_one hP0 hPc (mem_roots'.1 hr).2
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1
  · have hroot : Q.eval (b / q) = 0 := by
      rw [hdual, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map]
      refine Multiset.mem_map.2 ⟨b, hb, ?_⟩
      simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [div_mul_div_comm, mul_comm q b, div_self (mul_ne_zero (hBnz b hb) hq0), sub_self]
    have h2 := one_le_norm_root_of_coeff_zero_eq_one hQ0 hQc hroot
    rwa [norm_div, hq, div_one] at h2

end FunctionFieldLFunctionRoots
end G
end PadicSections
