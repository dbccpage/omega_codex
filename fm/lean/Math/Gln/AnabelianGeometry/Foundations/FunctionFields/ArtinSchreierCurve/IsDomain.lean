import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.LocalDisc.Statement

namespace PadicSections
namespace H

open Polynomial

private lemma natDegree_g (k : Type) [Field k] (q : ℕ) (hq : 2 ≤ q) :
    ((X : k[X]) ^ q - X).natDegree = q := by
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  omega

private lemma sq_ne_X_pow_sub_X_of_odd (k : Type) [Field k] (q : ℕ) (hq : 2 ≤ q) (hodd : Odd q)
    (h : k[X]) : h ^ 2 ≠ (X : k[X]) ^ q - X := by
  intro e
  have h1 := congrArg natDegree e
  rw [natDegree_pow, natDegree_g k q hq] at h1
  obtain ⟨m, hm⟩ := hodd
  omega

private lemma irreducible_X_sq_sub_C_X_pow_sub_X (k : Type) [Field k] (q : ℕ) (hq : 2 ≤ q) (hodd : Odd q) :
    Irreducible ((X : k[X][X]) ^ 2 - C ((X : k[X]) ^ q - X)) := by
  set g : k[X] := (X : k[X]) ^ q - X with hg
  have hmon : ((X : k[X][X]) ^ 2 - C g).Monic := monic_X_pow_sub_C g (by norm_num)
  rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := FractionRing k[X])]
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]; simp
  · intro x hx
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    have hint : IsIntegral k[X] (x ^ 2) := by rw [hx]; exact isIntegral_algebraMap
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := k[X]) (K := FractionRing k[X]) (by norm_num : 0 < 2) hint
    apply sq_ne_X_pow_sub_X_of_odd k q hq hodd y
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    rw [map_pow, hy, hx]

theorem artinSchreier_ring_isDomain : ArtinSchreierRingIsDomain := by
  intro q hqp k _ _ hq2
  have hq : 2 ≤ q := hqp.out.two_le
  have hodd : Odd q := hqp.out.odd_of_ne_two hq2
  apply AdjoinRoot.isDomain_of_prime
  have hP : Prime ((X : k[X][X]) ^ 2 - C ((X : k[X]) ^ q - X)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_X_sq_sub_C_X_pow_sub_X k q hq hodd)
  rw [← MulEquiv.prime_iff (Polynomial.Bivariate.swap (R := k))]
  have hs : Polynomial.Bivariate.swap (R := k)
      ((X : k[X][X]) ^ q - X - C ((X : k[X]) ^ 2)) =
      -((X : k[X][X]) ^ 2 - C ((X : k[X]) ^ q - X)) := by
    rw [map_sub, map_sub, map_pow, Polynomial.Bivariate.swap_Y, Polynomial.Bivariate.swap_C,
      Polynomial.map_pow, map_X]
    simp only [C_sub, C_pow]
    ring
  rw [hs]
  exact hP.neg

end H
end PadicSections
