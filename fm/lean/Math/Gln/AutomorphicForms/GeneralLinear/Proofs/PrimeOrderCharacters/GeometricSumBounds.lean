import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CharacterFamilies

open Finset

namespace GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli

theorem not_dvd_y {ℓ p y : ℕ} (hℓ : ℓ.Prime) (hp : p ≠ 0) (hd : ℓ ∣ ∑ i ∈ range p, y ^ i) :
    ¬ ℓ ∣ y := by
  have := Fact.mk hℓ
  intro h
  have hy : ∑ i ∈ range p, (y : ZMod ℓ) ^ i = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    exact this
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h] at hy
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  simp [Finset.sum_range_succ'] at hy

theorem modp {p ℓ y : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hd : ℓ ∣ ∑ i ∈ range p, y ^ i) (hpy : p ∣ y) :
    ℓ % p = 1 := by
  have := Fact.mk hℓ
  have := Fact.mk hp
  have hny := not_dvd_y hℓ hp.ne_zero hd
  have hy : ∑ i ∈ range p, (y : ZMod ℓ) ^ i = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    exact this
  have y3 : (y : ZMod ℓ) ^ p = 1 := by
    have h1 := geom_sum_mul (y : ZMod ℓ) p
    rw [hy, zero_mul] at h1
    exact (sub_eq_zero.mp h1.symm)
  have hy0 : (y : ZMod ℓ) ≠ 0 := fun h => hny ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hℓp : ℓ ≠ p := fun h => hny (h ▸ hpy)
  have y1 : (y : ZMod ℓ) ≠ 1 := by
    intro h
    rw [h] at hy
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hy
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hy))
  have ho : orderOf (y : ZMod ℓ) = p := orderOf_eq_prime y3 y1
  have hdvd : p ∣ ℓ - 1 := ho ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy0)
  have h2 := (Nat.modEq_iff_dvd' hℓ.one_lt.le).mpr hdvd
  unfold Nat.ModEq at h2
  rw [← h2, Nat.mod_eq_of_lt hp.one_lt]

theorem fiber {p ℓ a : ℕ} (hp : p ≠ 0) (hℓ : ℓ.Prime) (ha : ¬ ℓ ∣ a) (Z : Finset ℕ)
    (hZ : ∀ x ∈ Z, x < ℓ ∧ ℓ ∣ ∑ i ∈ range p, (a * x) ^ i) : #Z ≤ p := by
  have := Fact.mk hℓ
  have ha' : (a : ZMod ℓ) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let g : ℕ → ZMod ℓ := fun x => (a : ZMod ℓ) * x
  have hinj : Set.InjOn g Z := by
    intro x hx y hy hxy
    have h1 : (a : ZMod ℓ) * (x - y) = 0 := by simp only [g] at hxy; linear_combination hxy
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h ha'
    · have h2 : (x : ZMod ℓ) = y := sub_eq_zero.mp h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hZ x hx).1, Nat.mod_eq_of_lt (hZ y hy).1] at h2
      exact h2
  have hne : (Polynomial.X ^ p - Polynomial.C (1 : ZMod ℓ)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hp) _
  have hsub : (Z.image g).val ⊆ (Polynomial.X ^ p - Polynomial.C (1 : ZMod ℓ)).roots := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    have hy : ∑ i ∈ range p, ((a * x : ℕ) : ZMod ℓ) ^ i = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).mpr (hZ x hx).2
      push_cast at this ⊢
      exact this
    have h1 := geom_sum_mul ((a * x : ℕ) : ZMod ℓ) p
    rw [hy, zero_mul] at h1
    have h2 := sub_eq_zero.mp h1.symm
    push_cast at h2
    exact h2
  have h3 := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injOn hinj, Polynomial.natDegree_X_pow_sub_C] at h3
  exact h3

theorem phi_le (p y : ℕ) (hy : 1 ≤ y) : ∑ i ∈ range p, y ^ i ≤ p * y ^ p := by
  calc ∑ i ∈ range p, y ^ i ≤ ∑ i ∈ range p, y ^ p :=
        Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right hy (Finset.mem_range.mp hi).le
    _ = p * y ^ p := by simp

theorem phi_ge (p y : ℕ) (hp : 2 ≤ p) (hy : 1 ≤ y) : 2 ≤ ∑ i ∈ range p, y ^ i := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, pow_one, pow_zero]
  omega

end GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli
