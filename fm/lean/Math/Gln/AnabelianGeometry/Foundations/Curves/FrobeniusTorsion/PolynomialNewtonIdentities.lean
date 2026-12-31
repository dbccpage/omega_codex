import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.ReversePolynomial
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.SymmetricNewtonIdentities

namespace PadicSections
namespace G
open Polynomial WeilBoundSetting

theorem map_reverse_complex_of_monic (P : ℤ[X]) (hP : P.Monic) :
    P.reverse.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
  ext i
  rw [coeff_map, coeff_reverse, coeff_reverse, hP.natDegree_map, coeff_map]

theorem weil_polynomial_reciprocity_holds : WeilPolynomialReciprocity := by
  intro P Q hQ hP h
  have ha0 : ∀ a ∈ complexRoots P, a ≠ 0 := by
    rintro a ha rfl
    have h1 := h 0 ha
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    simp at h1
    linarith
  have hinv := complexRoots_map_div_of_norm_sq P Q hQ hP h
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X, map_reverse_complex_of_monic P hP, ← coeff_map,
    ← prod_X_sub_C_complexRoots P hP, reverse_prod_X_sub_C₃, coeff_zero_multiset_prod, Multiset.map_map,
    multiset_prod_comp, Multiset.map_map]
  set s := complexRoots P with hs
  simp only [Function.comp_def, sub_comp, X_comp, C_comp, eq_intCast, Int.cast_natCast,
    coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
  have hn : s.map (fun a => -((Q : ℂ) / a)) = s.map (fun a => -a) := by
    conv_rhs => rw [← hinv]
    rw [Multiset.map_map]; rfl
  calc (s.map fun x => C (Q : ℂ) * X - C x).prod
      = ((s.map fun a => (Q : ℂ) / a).map fun x => C (Q : ℂ) * X - C x).prod := by rw [hinv]
    _ = (s.map fun a => C (-((Q : ℂ) / a)) * (1 - C a * X)).prod := by
        rw [Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a ha => ?_
        have e : (Q : ℂ) / a * a = Q := div_mul_cancel₀ _ (ha0 a ha)
        simp only [Function.comp_apply]
        rw [show C (Q : ℂ) = C ((Q : ℂ) / a) * C a by rw [← C_mul, e], C_neg]
        ring
    _ = C (s.map fun a => -((Q : ℂ) / a)).prod * (s.map fun a => 1 - C a * X).prod := by
        rw [Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map]; rfl
    _ = _ := by rw [hn]

theorem polynomial_newton_identities_holds : PolynomialNewtonIdentities := by
  intro P n t hP hn ht k hk
  have hroots : Multiset.card (P.map (Int.castRingHom ℂ)).roots =
      (P.map (Int.castRingHom ℂ)).natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hco : ∀ m : ℕ, m ≤ n → ((P.coeff m : ℤ) : ℂ) = (-1) ^ (n - m) * (complexRoots P).esymm (n - m) := by
    intro m hm
    have e := coeff_eq_esymm_roots_of_card hroots (k := m) (by rw [hP.natDegree_map, hn]; exact hm)
    rw [coeff_map, (hP.map _).leadingCoeff, one_mul, hP.natDegree_map, hn] at e
    exact e
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [hco (n - k) (by omega), Nat.sub_sub_self hk]
  rw [Finset.sum_congr rfl fun i hi => by
    have hi' := Finset.mem_range.1 hi
    rw [hco _ (by omega), show n - (n - k + i + 1) = k - 1 - i by omega, ← ht (i + 1) (by omega)]]
  exact multiset_newton_identity_esymm (complexRoots P) k

end G
end PadicSections
