import Mathlib

namespace PadicSections
namespace G
namespace RadicalCoverProducts

theorem prod_zpow_eq_zpow_sum₉ {G ι : Type} [CommGroup G] (a : G) (f : ι → ℤ) (s : Finset ι) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

theorem mul_prod_pow_eq_mul_prod_zpow_sum {L : Type} [Field L] {r J t : ℕ} (vv : Fin r → L) (hv : ∀ i, vv i ≠ 0)
    (C : Fin J → Fin r → ℤ) (Aa : Fin t → Fin r → ℤ) (P : Fin J → ℕ) (Q : Fin t → ℕ) (a : L) :
    a * (∏ jj, (∏ i0, vv i0 ^ C jj i0) ^ P jj) * ∏ i, (∏ i0, vv i0 ^ Aa i i0) ^ Q i =
      a * ∏ i0, vv i0 ^ (∑ jj, C jj i0 * (P jj : ℤ) + ∑ i, Aa i i0 * (Q i : ℤ)) := by
  let V : Fin r → Lˣ := fun i => Units.mk0 (vv i) (hv i)
  have hV : ∀ (i : Fin r) (z : ℤ), vv i ^ z = ((V i ^ z : Lˣ) : L) := fun i z => by
    rw [Units.val_zpow_eq_zpow_val]; rfl
  simp only [hV, ← Units.coe_prod, ← Units.val_pow_eq_pow_val]
  rw [mul_assoc, ← Units.val_mul]
  congr 2
  simp only [← Finset.prod_pow]
  simp only [← zpow_natCast, ← zpow_mul]
  rw [Finset.prod_comm (s := Finset.univ (α := Fin J)), Finset.prod_comm (s := Finset.univ (α := Fin t)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i0 _ => ?_
  rw [zpow_add, prod_zpow_eq_zpow_sum₉, prod_zpow_eq_zpow_sum₉]

end RadicalCoverProducts
end G
end PadicSections
