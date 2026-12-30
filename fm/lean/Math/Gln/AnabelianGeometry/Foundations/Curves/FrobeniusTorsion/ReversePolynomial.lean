import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G
open Polynomial WeilBoundSetting

theorem prod_X_sub_C_complexRoots (P : ℤ[X]) (hP : P.Monic) :
    ((complexRoots P).map fun a => X - C a).prod = P.map (Int.castRingHom ℂ) :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP.map _) IsAlgClosed.card_roots_eq_natDegree

theorem card_complexRoots_eq_natDegree (P : ℤ[X]) (hP : P.Monic) : (complexRoots P).card = P.natDegree := by
  rw [complexRoots, IsAlgClosed.card_roots_eq_natDegree, hP.natDegree_map]

theorem complexRoots_map_conj (P : ℤ[X]) (hP : P.Monic) : (complexRoots P).map (starRingEnd ℂ) = complexRoots P := by
  have h := (hP.map (Int.castRingHom ℂ)).roots_map_of_card_eq_natDegree (starRingEnd ℂ)
    IsAlgClosed.card_roots_eq_natDegree
  rw [Polynomial.map_map, RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ))
    (Int.castRingHom ℂ)] at h
  simpa [complexRoots] using h

theorem complexRoots_map_div_of_norm_sq (P : ℤ[X]) (Q : ℕ) (hQ : 1 ≤ Q) (hP : P.Monic)
    (h : ∀ α ∈ complexRoots P, ‖α‖ ^ 2 = (Q : ℝ)) : (complexRoots P).map (fun a => (Q : ℂ) / a) = complexRoots P := by
  conv_rhs => rw [← complexRoots_map_conj P hP]
  refine Multiset.map_congr rfl fun a ha => ?_
  have e := RCLike.mul_conj a
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := h 0 ha
    simp at this
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  rw [div_eq_iff ha0, mul_comm, e]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (h a ha)
  push_cast at h2
  exact h2.symm

theorem reverse_X_sub_C (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  ext i
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases i with _ | _ | i
  · rw [revAt_le (by omega)]; simp [coeff_X, coeff_C, coeff_one]
  · rw [revAt_le (by omega)]; simp [coeff_X, coeff_C, coeff_one]
  · have : revAt 1 (i + 2) = i + 2 := by
      show (if i + 2 ≤ 1 then 1 - (i + 2) else i + 2) = i + 2
      exact if_neg (by omega)
    rw [this]; simp [coeff_X, coeff_one]

theorem reverse_prod_X_sub_C₃ (s : Multiset ℂ) :
    ((s.map fun a => X - C a).prod).reverse = (s.map fun a => 1 - C a * X).prod := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C.map_one, reverse_C]
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih,
      reverse_X_sub_C, Multiset.map_cons, Multiset.prod_cons]

end G
end PadicSections
