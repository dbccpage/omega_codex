import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs

namespace ThetaAlgebraization.CharacterLemmas

open Matrix MvPolynomial AnalyticThetaSeries.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ → k} {θ : RationalVectorPair n → k}
  {a b c l : RationalVectorPair n}

omit [Fintype n] [DecidableEq n] in
theorem mem : a ∈ IntegralVectors₂ n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧ ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [IntegralVectors₂, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

omit [DecidableEq n] in
theorem dot_int {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (hv : ∀ i, ∃ z : ℤ, v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using hv
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem exists_int_sy_of_mem_La (ha : a ∈ IntegralVectors₂ n) (hb : b ∈ IntegralVectors₂ n) : ∃ z : ℤ, sy a b = z := by
  obtain ⟨s, hs⟩ := dot_int (mem.1 ha).1 (mem.1 hb).2
  obtain ⟨t, ht⟩ := dot_int (mem.1 ha).2 (mem.1 hb).1
  exact ⟨s - t, by rw [sy, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem up {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ IntegralVectors₂ n) : N • a ∈ IntegralVectors₂ n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem nsmul_pq_mem_integralVectors2 (hm : m ≠ 0) (b : ThetaIndex n m) : m • pq b ∈ IntegralVectors₂ n := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  exact mem.2 ⟨fun i => ⟨b.1 i, by simp [pq]; field_simp⟩, fun i => ⟨b.2 i, by simp [pq]; field_simp⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem exists_sub_pq_mem_integralVectors2 (hm : m ≠ 0) (h : m • c ∈ IntegralVectors₂ n) : ∃ b : ThetaIndex n m, c - pq b ∈ IntegralVectors₂ n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((mem.1 h).1 i)
  choose t ht using fun i => this _ ((mem.1 h).2 i)
  exact ⟨(s, t), mem.2 ⟨hs, ht⟩⟩

theorem e_zpow (h : ThetaRelations₂ r e θ) (z : ℤ) (s : ℚ) : e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end ThetaAlgebraization.CharacterLemmas
