import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {F : Type*} [Field F]

theorem X_sub_C_eq_C_neg_mul_one_sub_C_inv_mul_X {r : F} (hr : r ≠ 0) : X - C r = C (-r) * (1 - C r⁻¹ * X) := by
  rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hr]
  simp only [C_neg, C_1]
  ring

theorem eval_zero_prod_one_sub_C_mul_X (B : Multiset F) : ((B.map fun b => 1 - C b * X).prod).eval 0 = 1 := by
  rw [eval_multiset_prod, Multiset.map_map]
  have : ∀ b ∈ B, ((fun p : F[X] => p.eval 0) ∘ fun b => 1 - C b * X) b = 1 := by
    intro b _; simp
  rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.prod_replicate, one_pow]

theorem reciprocalRoots_factor [IsAlgClosed F] {P : F[X]} (h0 : P.coeff 0 = 1) :
    P = ((P.roots.map (·⁻¹)).map fun b => 1 - C b * X).prod ∧
      (P.roots.map (·⁻¹)).card = P.natDegree ∧ (∀ r ∈ P.roots, r ≠ 0) := by
  have hnz : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr h
    subst h
    have h1 := (mem_roots'.1 hr).2
    rw [IsRoot, ← coeff_zero_eq_eval_zero, h0] at h1
    exact one_ne_zero h1
  have hP := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have hm : (P.roots.map fun a => X - C a) =
      P.roots.map fun a => C (-a) * (1 - C a⁻¹ * X) :=
    Multiset.map_congr rfl fun a ha => X_sub_C_eq_C_neg_mul_one_sub_C_inv_mul_X (hnz a ha)
  rw [hm, Multiset.prod_map_mul] at hP
  set Q := (P.roots.map fun a => 1 - C a⁻¹ * X).prod with hQ
  have hQ' : Q = ((P.roots.map (·⁻¹)).map fun b => 1 - C b * X).prod := by
    rw [hQ, Multiset.map_map]; rfl
  have hc : C P.leadingCoeff * (P.roots.map fun a => C (-a)).prod = C (P.leadingCoeff * (P.roots.map fun a => -a).prod) := by
    rw [C_mul, ← Multiset.prod_hom' (f := (C : F →+* F[X]))]
  rw [← mul_assoc, hc] at hP
  have hQ0 : Q.eval 0 = 1 := by rw [hQ']; exact eval_zero_prod_one_sub_C_mul_X _
  have hk : P.leadingCoeff * (P.roots.map fun a => -a).prod = 1 := by
    have := congrArg (eval 0) hP
    rw [eval_mul, eval_C, hQ0, mul_one, ← coeff_zero_eq_eval_zero, h0] at this
    exact this
  rw [hk, C_1, one_mul] at hP
  refine ⟨?_, ?_, hnz⟩
  · rw [← hQ', hP]
  · rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]

end FunctionFieldLFunctionRoots
end G
end PadicSections
