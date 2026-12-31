import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PsiOnFractions

open Polynomial

abbrev VanishingPolyWithZero {R : Type} [CommRing R] (Y : Finset R) : R[X] := X * ∏ a ∈ Y, (X - C a)

theorem monic_Ep {R : Type} [CommRing R] (Y : Finset R) : (VanishingPolyWithZero Y).Monic :=
  monic_X.mul (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a)

theorem natDegree_Ep_le_card_add_one {R : Type} [CommRing R] (Y : Finset R) : (VanishingPolyWithZero Y).natDegree ≤ Y.card + 1 := by
  refine (natDegree_mul_le).trans ?_
  have h1 : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
  have h2 : (∏ a ∈ Y, (X - C a)).natDegree ≤ Y.card := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (f := fun a : R => ((X : R[X]) - C a).natDegree) (g := fun _ => 1)
      fun a _ => natDegree_X_sub_C_le a).trans ?_
    simp
  omega

theorem prime_dvd_Ep_pow_sub_expand {R : Type} [CommRing R] (p f : ℕ) (hp : p.Prime) (Y : Finset R)
    (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) :
    ((p : ℕ) : R[X]) ∣ VanishingPolyWithZero Y ^ (p ^ f) - expand R (p ^ f) (VanishingPolyWithZero Y) := by
  set I : Ideal R[X] := Ideal.span {((p : ℕ) : R[X])}
  have key : ∀ x y : R[X], ((p : ℕ) : R[X]) ∣ x - y ↔ Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
    intro x y
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [key]
  have hfac : ∀ a ∈ Y, Ideal.Quotient.mk I ((X - C a) ^ (p ^ f)) = Ideal.Quotient.mk I (X ^ (p ^ f) - C a) := by
    intro a ha
    rw [← key]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (X - C a) (C a) f
    have h2 : (C a : R[X]) ^ (p ^ f) = C a := by rw [← C_pow, hY a ha]
    rw [sub_add_cancel, h2] at hr
    refine ⟨-((X - C a) * C a * r), ?_⟩
    rw [hr]; ring
  have hE : expand R (p ^ f) (VanishingPolyWithZero Y) = X ^ (p ^ f) * ∏ a ∈ Y, (X ^ (p ^ f) - C a) := by
    simp [VanishingPolyWithZero, map_prod]
  rw [hE, VanishingPolyWithZero, mul_pow, ← Finset.prod_pow, map_mul, map_mul, map_prod, map_prod]
  congr 1
  exact Finset.prod_congr rfl hfac

theorem vanishingPolyWithZero_key {R : Type} [CommRing R] (p f κ : ℕ) (hp : p.Prime) (hκ : (p : R) ^ κ = 0)
    (Y : Finset R) (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) :
    expand R (p ^ f) (VanishingPolyWithZero Y) ^ (p ^ κ) = VanishingPolyWithZero Y ^ (p ^ f * p ^ κ) := by
  have h := dvd_sub_pow_of_dvd_sub (prime_dvd_Ep_pow_sub_expand p f hp Y hY) κ
  have h0 : ((p : ℕ) : R[X]) ^ (κ + 1) = 0 := by
    rw [← map_natCast C, ← C_pow, pow_succ, hκ, zero_mul, C_0]
  rw [h0, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h
  exact h.symm

end PsiOnFractions
end G
end PadicSections
