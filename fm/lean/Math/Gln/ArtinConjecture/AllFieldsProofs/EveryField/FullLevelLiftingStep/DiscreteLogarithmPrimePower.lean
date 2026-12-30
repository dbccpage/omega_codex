import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep

section DiscreteLogarithmBaseOneAddPrimePow
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicValNat_one_add_pow_pow_sub_one (hp2 : p ≠ 2) {a : ℕ} (ha : 0 < a) {j : ℕ} (hj : j ≠ 0) :
    padicValNat p ((1 + p ^ a) ^ j - 1) = a + padicValNat p j := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hpa : 0 < p ^ a := pow_pos hp.out.pos a
  have hx : ¬ p ∣ 1 + p ^ a := by
    intro hd
    have h1 : p ∣ p ^ a := dvd_pow_self p ha.ne'
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_left h1).1 hd))
  have h := padicValNat.pow_sub_pow (x := 1 + p ^ a) (y := 1) hodd (by omega)
    (by rw [Nat.add_sub_cancel_left]; exact dvd_pow_self p ha.ne') hx hj
  rw [one_pow, Nat.add_sub_cancel_left, padicValNat.prime_pow] at h
  exact h

theorem one_lt_one_add_prime_pow_pow {a j : ℕ} (hj : j ≠ 0) : 1 < (1 + p ^ a) ^ j :=
  Nat.one_lt_pow hj (by have := pow_pos hp.out.pos a; omega)

theorem one_add_prime_pow_pow_eq_one (hp2 : p ≠ 2) {a : ℕ} (ha : 0 < a) (T : ℕ) :
    ((1 + p ^ a : ℕ) : ZMod (p ^ (a + T))) ^ (p ^ T) = 1 := by
  have hT : p ^ T ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hd : p ^ (a + T) ∣ (1 + p ^ a) ^ (p ^ T) - 1 := by
    rw [padicValNat_dvd_iff_le (by have := one_lt_one_add_prime_pow_pow (p := p) (a := a) hT; omega), padicValNat_one_add_pow_pow_sub_one hp2 ha hT,
      padicValNat.prime_pow]
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2
    ((Nat.modEq_iff_dvd' (one_lt_one_add_prime_pow_pow (p := p) (a := a) hT).le).2 hd).symm
  rw [← Nat.cast_pow, this, Nat.cast_one]

theorem prime_pow_dvd_of_one_add_pow_eq_one (hp2 : p ≠ 2) {a : ℕ} (ha : 0 < a) {T j : ℕ}
    (h : ((1 + p ^ a : ℕ) : ZMod (p ^ (a + T))) ^ j = 1) : p ^ T ∣ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact dvd_zero _
  have hj' : j ≠ 0 := hj.ne'
  have h1 := one_lt_one_add_prime_pow_pow (p := p) (a := a) hj'
  have h' : (((1 + p ^ a) ^ j : ℕ) : ZMod (p ^ (a + T))) = ((1 : ℕ) : ZMod (p ^ (a + T))) := by
    rw [Nat.cast_pow, Nat.cast_one]; exact h
  have hd := (Nat.modEq_iff_dvd' h1.le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h').symm
  rw [padicValNat_dvd_iff_le (by omega), padicValNat_one_add_pow_pow_sub_one hp2 ha hj'] at hd
  exact (padicValNat_dvd_iff_le hj').2 (by omega)

omit hp in
theorem zmod_natCast_prime_pow_eq_zero (a T : ℕ) : (p : ZMod (p ^ (a + T))) ^ (a + T) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem exists_discreteLogarithm_one_add_prime_pow (hp2 : p ≠ 2) {a : ℕ} (ha : 0 < a) (T : ℕ) (C : ZMod (p ^ (a + T))) :
    ∃ m : ℕ, ((1 + p ^ a : ℕ) : ZMod (p ^ (a + T))) ^ m = 1 + (p : ZMod (p ^ (a + T))) ^ a * C := by
  have : NeZero (p ^ (a + T)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set Zc : ZMod (p ^ (a + T)) := ((1 + p ^ a : ℕ) : ZMod (p ^ (a + T))) with hZc
  have hZ : Zc = 1 + (p : ZMod (p ^ (a + T))) ^ a := by rw [hZc]; push_cast; rfl
  let g : ℕ → ZMod (p ^ (a + T)) := fun c => 1 + (p : ZMod (p ^ (a + T))) ^ a * (c : ZMod (p ^ (a + T)))
  have hred : ∀ C : ZMod (p ^ (a + T)), 1 + (p : ZMod (p ^ (a + T))) ^ a * C = g (C.val % p ^ T) := by
    intro C
    have e1 : (C.val : ZMod (p ^ (a + T))) = C := ZMod.natCast_zmod_val C
    have e2 := Nat.div_add_mod C.val (p ^ T)
    conv_lhs => rw [← e1, ← e2]
    simp only [g]
    push_cast
    have e3 : (p : ZMod (p ^ (a + T))) ^ a * ((p : ZMod (p ^ (a + T))) ^ T * ((C.val / p ^ T : ℕ) : ZMod (p ^ (a + T)))) =
        (p : ZMod (p ^ (a + T))) ^ (a + T) * ((C.val / p ^ T : ℕ) : ZMod (p ^ (a + T))) := by rw [← mul_assoc, ← pow_add]
    rw [mul_add, e3, zmod_natCast_prime_pow_eq_zero, zero_mul, zero_add]
  have hpowS : ∀ j : ℕ, ∃ C : ZMod (p ^ (a + T)), Zc ^ j = 1 + (p : ZMod (p ^ (a + T))) ^ a * C := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨C + 1 + (p : ZMod (p ^ (a + T))) ^ a * C, by rw [pow_succ, hC, hZ]; ring⟩
  have hT : p ^ T ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hunit : IsUnit Zc := by
    have h1 := one_add_prime_pow_pow_eq_one hp2 ha T
    have h2 : Zc * Zc ^ (p ^ T - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hT)]
      exact h1
    exact ⟨⟨Zc, Zc ^ (p ^ T - 1), h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  have inj : Set.InjOn (fun j : ℕ => Zc ^ j) (Finset.range (p ^ T) : Set ℕ) := by
    have key : ∀ i j : ℕ, i ≤ j → j < p ^ T → Zc ^ i = Zc ^ j → i = j := by
      intro i j hij hj h
      have h2 : Zc ^ i * Zc ^ (j - i) = Zc ^ i * 1 := by rw [← pow_add, Nat.add_sub_cancel' hij, mul_one, h]
      have h3 := (hunit.pow i).mul_left_cancel h2
      have h4 := prime_pow_dvd_of_one_add_pow_eq_one hp2 ha h3
      have h5 := Nat.eq_zero_of_dvd_of_lt h4 (by omega)
      omega
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases le_total i j with hij | hij
    · exact key i j hij hj h
    · exact (key j i hij hi h.symm).symm
  let A := (Finset.range (p ^ T)).image (fun j : ℕ => Zc ^ j)
  let B := (Finset.range (p ^ T)).image g
  have hAB : A ⊆ B := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨C', hC'⟩ := hpowS j
    exact Finset.mem_image.2 ⟨C'.val % p ^ T, Finset.mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hT)),
      by rw [hC', hred]⟩
  have hcA : A.card = p ^ T := by rw [Finset.card_image_of_injOn inj, Finset.card_range]
  have hcB : B.card ≤ p ^ T := (Finset.card_image_le).trans (Finset.card_range _).le
  have hEq : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
  have hmem : 1 + (p : ZMod (p ^ (a + T))) ^ a * C ∈ A := by
    rw [hEq, hred]
    exact Finset.mem_image.2 ⟨C.val % p ^ T, Finset.mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hT)), rfl⟩
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1 hmem
  exact ⟨m, hm⟩

end DiscreteLogarithmBaseOneAddPrimePow

end ArtinAllFieldsProofs.OrderLiftingStep
