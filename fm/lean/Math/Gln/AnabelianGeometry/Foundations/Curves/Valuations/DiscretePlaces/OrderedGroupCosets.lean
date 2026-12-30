import Mathlib

noncomputable section

namespace PadicSections
namespace V

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

theorem pow_le_self_of_le_one_of_one_le (γ : G) (hγ : γ ≤ 1) {m : ℕ} (hm : 1 ≤ m) : γ ^ m ≤ γ := by
  simpa using pow_le_pow_right_of_le_one' hγ hm

theorem pow_lt_one (γ : G) (hγ : γ < 1) {m : ℕ} (hm : 1 ≤ m) : γ ^ m < 1 :=
  lt_of_le_of_lt (pow_le_self_of_le_one_of_one_le γ hγ.le hm) hγ

omit [LinearOrder G] [IsOrderedMonoid G] in
theorem zpow_eq_pow_or_eq_inv_pow (γ : G) (j : ℤ) : (∃ m : ℕ, γ ^ j = γ ^ m ∧ j = m) ∨
    ∃ m : ℕ, γ ^ j = (γ ^ m)⁻¹ ∧ j = -(m : ℤ) := by
  rcases Int.eq_nat_or_neg j with ⟨m, rfl | rfl⟩
  · exact Or.inl ⟨m, by simp, rfl⟩
  · exact Or.inr ⟨m, by simp, rfl⟩

theorem eq_of_div_mem_zpowers_of_le_of_lt_one (γ : G) (hγ : γ < 1) {δ δ' : G} (h1 : γ ≤ δ) (h2 : δ < 1) (h3 : γ ≤ δ')
    (h4 : δ' < 1) (h : δ / δ' ∈ Subgroup.zpowers γ) : δ = δ' := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h
  rcases zpow_eq_pow_or_eq_inv_pow γ j with ⟨m, hm, -⟩ | ⟨m, hm, -⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [hm, pow_zero] at hj
      exact (div_eq_one.1 hj.symm)
    · exfalso
      have hδ : δ = δ' * γ ^ m := by rw [← hm, hj, mul_div_cancel]
      have : δ' * γ ^ m < γ := lt_of_le_of_lt (mul_le_mul_right (pow_le_self_of_le_one_of_one_le γ hγ.le hm0) δ')
        (mul_lt_of_lt_one_left' γ h4)
      exact absurd h1 (not_le.2 (hδ ▸ this))
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [hm, pow_zero, inv_one] at hj
      exact (div_eq_one.1 hj.symm)
    · exfalso
      have hδ : δ' = δ * γ ^ m := by
        rw [hm] at hj
        have : γ ^ m = δ' / δ := by rw [← inv_div, ← hj, inv_inv]
        rw [this, mul_div_cancel]
      have : δ * γ ^ m < γ := lt_of_le_of_lt (mul_le_mul_right (pow_le_self_of_le_one_of_one_le γ hγ.le hm0) δ)
        (mul_lt_of_lt_one_left' γ h2)
      exact absurd h3 (not_le.2 (hδ ▸ this))


theorem exists_greatest_lt_one_generator (γ : G) (hγ : γ < 1) (n : ℕ)
    (H : ∀ (r : ℕ) (δ : Fin r → G), (∀ i j, i ≠ j → δ i / δ j ∉ Subgroup.zpowers γ) → r ≤ n) :
    ∃ π : G, π < 1 ∧ (∀ δ : G, δ < 1 → δ ≤ π) ∧ ∀ δ : G, ∃ k : ℤ, δ = π ^ k := by
  classical
  have hpow : ∀ δ : G, ∃ k : ℕ, 0 < k ∧ δ ^ k ∈ Subgroup.zpowers γ := by
    intro δ
    by_contra hno
    simp only [not_exists, not_and] at hno
    have := H (n + 1) (fun i => δ ^ (i : ℕ)) (by
      intro i j hij hmem
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · apply hno ((j : ℕ) - i) (by omega)
        rw [pow_sub δ h.le, ← div_eq_mul_inv, ← inv_div]
        exact Subgroup.inv_mem _ hmem
      · apply hno ((i : ℕ) - j) (by omega)
        rw [pow_sub δ h.le, ← div_eq_mul_inv]
        exact hmem)
    omega
  have hSfin : {δ : G | γ ≤ δ ∧ δ < 1}.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding _ hinf
    have := H (n + 1) (fun i => (e (i : ℕ) : G)) (by
      intro i j hij hmem
      apply hij
      have := eq_of_div_mem_zpowers_of_le_of_lt_one γ hγ (e (i : ℕ)).2.1 (e (i : ℕ)).2.2 (e (j : ℕ)).2.1 (e (j : ℕ)).2.2 hmem
      exact Fin.ext (e.injective (Subtype.ext this)))
    omega
  have hγS : γ ∈ {δ : G | γ ≤ δ ∧ δ < 1} := ⟨le_rfl, hγ⟩
  let π := hSfin.toFinset.max' ⟨γ, hSfin.mem_toFinset.2 hγS⟩
  have hπS : π ∈ {δ : G | γ ≤ δ ∧ δ < 1} := hSfin.mem_toFinset.1 (Finset.max'_mem _ _)
  have hπmax : ∀ δ ∈ {δ : G | γ ≤ δ ∧ δ < 1}, δ ≤ π := fun δ hδ =>
    Finset.le_max' _ δ (hSfin.mem_toFinset.2 hδ)
  have hbelow : ∀ δ : G, δ < 1 → δ ≤ π := by
    intro δ hδ
    by_cases h : γ ≤ δ
    · exact hπmax δ ⟨h, hδ⟩
    · exact (lt_of_not_ge h).le.trans hπS.1
  have hnat : ∀ δ : G, ∀ N : ℕ, 0 < N → δ ^ N ≤ 1 → δ ^ N ∈ Subgroup.zpowers γ →
      ∃ m : ℕ, δ ^ N = γ ^ m := by
    intro δ N _ hle hmem
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.1 hmem
    rcases zpow_eq_pow_or_eq_inv_pow γ s with ⟨m, hm, -⟩ | ⟨m, hm, -⟩
    · exact ⟨m, by rw [← hs, hm]⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact ⟨0, by rw [← hs, hm, pow_zero, inv_one]⟩
      · exfalso
        have h1 : 1 < (γ ^ m)⁻¹ := one_lt_inv'.2 (pow_lt_one γ hγ hm0)
        rw [← hm, hs] at h1
        exact absurd hle (not_le.2 h1)
  obtain ⟨k0, hk00, hk0⟩ := hpow π
  obtain ⟨m0, hm0⟩ := hnat π k0 hk00 (pow_lt_one π hπS.2 hk00).le hk0
  have hyp445 : 1 ≤ m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · exfalso
      have := pow_lt_one π hπS.2 hk00
      rw [hm0, h, pow_zero] at this
      exact lt_irrefl _ this
    · exact h
  have hle1 : ∀ δ : G, δ ≤ 1 → ∃ k : ℕ, δ = π ^ k := by
    intro δ hδ
    obtain ⟨N, hN0, hN⟩ := hpow δ
    obtain ⟨m, hm⟩ := hnat δ N hN0 (pow_le_one' hδ N) hN
    have hex : ∃ j : ℕ, π ^ j < δ := by
      refine ⟨k0 * (m + 1), ?_⟩
      calc π ^ (k0 * (m + 1)) = γ ^ (m0 * (m + 1)) := by rw [pow_mul, hm0, ← pow_mul]
        _ ≤ γ ^ (m + 1) := pow_le_pow_right_of_le_one' hγ.le (Nat.le_mul_of_pos_left _ hyp445)
        _ < γ ^ m := by rw [pow_succ]; exact mul_lt_of_lt_one_right' _ hγ
        _ = δ ^ N := hm.symm
        _ ≤ δ := pow_le_self_of_le_one_of_one_le δ hδ hN0
    let j := Nat.find hex
    have hj : π ^ j < δ := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h0
      have := hj
      rw [h0, pow_zero] at this
      exact absurd hδ (not_le.2 this)
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hmin : δ ≤ π ^ j' := not_lt.1 (Nat.find_min hex (by omega : j' < j))
    refine ⟨j', ?_⟩
    have hε1 : δ / π ^ j' ≤ 1 := div_le_one'.2 hmin
    have hεπ : π < δ / π ^ j' := by
      rw [lt_div_iff_mul_lt, ← pow_succ']
      rw [hj'] at hj
      exact hj
    rcases lt_or_eq_of_le hε1 with h | h
    · exact absurd (hbelow _ h) (not_le.2 hεπ)
    · exact (div_eq_one.1 h)
  refine ⟨π, hπS.2, hbelow, fun δ => ?_⟩
  rcases le_or_gt δ 1 with h | h
  · obtain ⟨k, hk⟩ := hle1 δ h
    exact ⟨k, by rw [hk, zpow_natCast]⟩
  · obtain ⟨k, hk⟩ := hle1 δ⁻¹ (inv_le_one'.2 h.le)
    refine ⟨-(k : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← hk, inv_inv]

end V
end PadicSections
