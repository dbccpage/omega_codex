import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Dec0Frob

open Polynomial

theorem mk_pow_sub {R : Type} [CommRing R] (p f : ℕ) (hp : p.Prime) (a : R) (ha : a ^ (p ^ f) = a) :
    Ideal.Quotient.mk (Ideal.span {(p : R[X])}) ((X - C a) ^ (p ^ f)) =
      Ideal.Quotient.mk (Ideal.span {(p : R[X])}) (X ^ (p ^ f) - C a) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (X - C a) (C a) f
  rw [sub_add_cancel, ← C_pow, ha] at hr
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-((X - C a) * C a * r), ?_⟩
  rw [hr]; ring

theorem frob_E {R : Type} [CommRing R] (p f : ℕ) (hp : p.Prime) (Y : Finset R)
    (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) :
    ∃ h : R[X], (X * ∏ a ∈ Y, (X - C a)) ^ (p ^ f) =
      expand R (p ^ f) (X * ∏ a ∈ Y, (X - C a)) + (p : R[X]) * h := by
  have key : Ideal.Quotient.mk (Ideal.span {(p : R[X])}) ((X * ∏ a ∈ Y, (X - C a)) ^ (p ^ f)) =
      Ideal.Quotient.mk (Ideal.span {(p : R[X])}) (expand R (p ^ f) (X * ∏ a ∈ Y, (X - C a))) := by
    rw [mul_pow, ← Finset.prod_pow, map_mul (expand R (p ^ f)), map_prod (expand R (p ^ f)), expand_X,
      map_mul, map_prod, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl (fun a ha => ?_)
    rw [mk_pow_sub p f hp a (hY a ha), map_sub (expand R (p ^ f)), expand_X, expand_C]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at key
  obtain ⟨h, hh⟩ := key
  exact ⟨h, by rw [← hh]; ring⟩

end Dec0Frob
end G
end PadicSections
