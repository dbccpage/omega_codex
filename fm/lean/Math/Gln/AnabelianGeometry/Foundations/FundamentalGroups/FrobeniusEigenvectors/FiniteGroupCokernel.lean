import Mathlib

namespace PadicSections
namespace G

theorem card_ker_smul_mem_range {G : Type} [AddCommGroup G] [Finite G] (φ : G →+ G) (y : G) :
    Nat.card φ.ker • y ∈ φ.range := by
  have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have e2 : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have e3 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have hR : 0 < Nat.card φ.range := Nat.card_pos
  have hc : Nat.card (G ⧸ φ.range) = Nat.card φ.ker := by
    rw [e2] at e1
    rw [e1, mul_comm (Nat.card φ.range)] at e3
    exact (Nat.eq_of_mul_eq_mul_right hR e3).symm
  have h0 := card_nsmul_eq_zero' (G := G ⧸ φ.range) (x := (y : G ⧸ φ.range))
  rw [hc, ← QuotientAddGroup.mk_nsmul] at h0
  exact (QuotientAddGroup.eq_zero_iff _).1 h0

theorem exists_bezout_of_coprime {r m : ℕ} (h : Nat.Coprime r m) : ∃ a b : ℤ, a * r + b * m = 1 := by
  refine ⟨Nat.gcdA r m, Nat.gcdB r m, ?_⟩
  have := Nat.gcd_eq_gcd_ab r m
  rw [h] at this
  push_cast at this
  linarith

theorem smul_mem_of_coprime_of_mul_smul_mem {X : Type} [AddCommGroup X] (R : AddSubgroup X) {x : X} {a r m : ℕ}
    (hc : Nat.Coprime r m) (h1 : (a * r) • x ∈ R) (h2 : m • x ∈ R) : a • x ∈ R := by
  obtain ⟨u, v, huv⟩ := exists_bezout_of_coprime hc
  have e0 : ((a : ℤ)) • x = u • (((a * r : ℕ) : ℤ) • x) + (v * a) • (((m : ℕ) : ℤ) • x) := by
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    linear_combination (a : ℤ) * huv.symm
  have e : a • x = u • ((a * r) • x) + (v * a) • (m • x) := by
    simpa only [natCast_zsmul] using e0
  rw [e]
  exact R.add_mem (R.zsmul_mem h1 u) (R.zsmul_mem h2 _)

theorem pow_mem_of_coprime_pow_mem {X : Type} [CommGroup X] (R : Subgroup X) {x : X} {a r m : ℕ}
    (hc : Nat.Coprime r m) (h1 : x ^ (a * r) ∈ R) (h2 : x ^ m ∈ R) : x ^ a ∈ R := by
  obtain ⟨u, v, huv⟩ := exists_bezout_of_coprime hc
  have e : x ^ a = (x ^ (a * r)) ^ u * (x ^ m) ^ (v * a) := by
    rw [← zpow_natCast, ← zpow_natCast x (a * r), ← zpow_natCast x m, ← zpow_mul, ← zpow_mul,
      ← zpow_add]
    congr 1
    push_cast
    linear_combination (a : ℤ) * huv.symm
  rw [e]
  exact R.mul_mem (R.zpow_mem h1 u) (R.zpow_mem h2 _)

end G
end PadicSections
