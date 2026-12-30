import Mathlib

namespace PadicSections
namespace G

theorem eq_one_of_pow_prime_pow_eq_one_of_ne {G₀ : Type} [Group G₀] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {z : G₀} {m n : ℕ} (hm : z ^ (p ^ m) = 1) (hn : z ^ (r ^ n) = 1) : z = 1 := by
  have hc : Nat.Coprime (p ^ m) (r ^ n) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hr).mpr hpr)
  have h2 := Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hm) hc
  exact orderOf_eq_one_iff.mp (h2.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hn))

theorem isPGroup_zpowers_of_pow_eq_one₂ {G₀ : Type} [Group G₀] {r : ℕ} {x : G₀} {n : ℕ} (hx : x ^ (r ^ n) = 1) :
    IsPGroup r (Subgroup.zpowers x) := by
  rintro ⟨g, k, rfl⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
  show (x ^ k) ^ (r ^ n) = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

theorem exists_pow_pow_eq_one_of_mem_isPGroup {G₀ : Type} [Group G₀] {r : ℕ} {H : Subgroup G₀} (hH : IsPGroup r H)
    {z : G₀} (hz : z ∈ H) : ∃ n : ℕ, z ^ (r ^ n) = 1 := by
  obtain ⟨n, hn⟩ := hH ⟨z, hz⟩
  exact ⟨n, by simpa using congrArg Subtype.val hn⟩

theorem sylow_exists_conj_eq_of_normal_pGroup {G₀ : Type} [Group G₀] [Finite G₀] {p r : ℕ} [hp : Fact p.Prime]
    [hr : Fact r.Prime] (hpr : p ≠ r) (P : Subgroup G₀) (hPn : P.Normal) (hP : IsPGroup p P)
    (x y : G₀) (hgen : ∀ g : G₀, ∃ q ∈ P, ∃ j : ℤ, g = q * y ^ j)
    {a b : ℕ} (hx : x ^ (r ^ a) = 1) (hy : y ^ (r ^ b) = 1) (hxy : x * y⁻¹ ∈ P) :
    ∃ u ∈ P, u⁻¹ * x * u = y := by
  obtain ⟨Q1, hQ1⟩ := (isPGroup_zpowers_of_pow_eq_one₂ hx).exists_le_sylow
  obtain ⟨Q2, hQ2⟩ := (isPGroup_zpowers_of_pow_eq_one₂ hy).exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G₀ Q2 Q1
  have hyQ2 : y ∈ Q2 := hQ2 (Subgroup.mem_zpowers y)
  have hx1 : x ∈ ((h • Q2 : Sylow r G₀) : Set G₀) := by rw [hh]; exact hQ1 (Subgroup.mem_zpowers x)
  rw [Sylow.coe_smul, Set.mem_smul_set] at hx1
  obtain ⟨q, hq, hqx⟩ := hx1
  have hx2 : h⁻¹ * x * h ∈ Q2 := by
    rw [← hqx, MulAut.smul_def, MulAut.conj_apply]
    simpa [mul_assoc] using hq
  obtain ⟨q0, hq0, j, rfl⟩ := hgen h
  have hyj : y ^ j ∈ Q2 := Subgroup.zpow_mem _ hyQ2 j
  have hx3 : q0⁻¹ * x * q0 ∈ Q2 := by
    have e : q0⁻¹ * x * q0 = y ^ j * ((q0 * y ^ j)⁻¹ * x * (q0 * y ^ j)) * (y ^ j)⁻¹ := by group
    rw [e]
    exact Q2.mul_mem (Q2.mul_mem hyj hx2) (Q2.inv_mem hyj)
  have hzQ : q0⁻¹ * x * q0 * y⁻¹ ∈ Q2 := Q2.mul_mem hx3 (Q2.inv_mem hyQ2)
  have hzP : q0⁻¹ * x * q0 * y⁻¹ ∈ P := by
    have e : q0⁻¹ * x * q0 * y⁻¹ = q0⁻¹ * (x * y⁻¹) * (y * q0 * y⁻¹) := by group
    rw [e]
    exact P.mul_mem (P.mul_mem (P.inv_mem hq0) hxy) (hPn.conj_mem q0 hq0 y)
  obtain ⟨m, hm⟩ := exists_pow_pow_eq_one_of_mem_isPGroup hP hzP
  obtain ⟨n, hn⟩ := exists_pow_pow_eq_one_of_mem_isPGroup Q2.isPGroup' hzQ
  have h1 := eq_one_of_pow_prime_pow_eq_one_of_ne hp.out hr.out hpr hm hn
  refine ⟨q0, hq0, ?_⟩
  rw [mul_inv_eq_one] at h1
  exact h1

end G
end PadicSections
