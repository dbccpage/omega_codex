import Mathlib

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

theorem ax_prime {p : ℕ} (hp : p.Prime) {c : ℕ} (hc : 2 ≤ c) :
    ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ ∑ i ∈ Finset.range p, (c ^ p) ^ i := by
  by_contra hne
  push Not at hne
  set S := ∑ i ∈ Finset.range p, (c ^ p) ^ i with hS
  have h1 : 1 < c ^ p := Nat.one_lt_pow hp.ne_zero hc
  have hlt : p < S := by
    have : ∑ _i ∈ Finset.range p, 1 < S :=
      Finset.sum_lt_sum (fun i _ => Nat.one_le_pow _ _ (by omega)) ⟨1, Finset.mem_range.2 hp.one_lt, by simpa using h1⟩
    simpa using this
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (n := S) (p := p) (by omega) (fun {d} hd hdS => by
    by_contra h; exact hne d hd h hdS)
  generalize S.primeFactorsList.length = e at he
  have h2 : 2 ≤ e := by
    by_contra h
    have : p ^ e ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at this
    omega
  have hd : p ^ 2 ∣ S := he ▸ pow_dvd_pow p h2
  haveI := Fact.mk hp
  have hSp : ((S : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ((dvd_pow_self p two_ne_zero).trans hd)
  have hc1 : (c : ZMod p) = 1 := by
    have := mul_geom_sum ((c : ZMod p) ^ p) p
    rw [hS] at hSp
    push_cast at hSp
    rw [hSp, mul_zero, ZMod.pow_card, ZMod.pow_card] at this
    exact (sub_eq_zero.1 this.symm)
  have hz : (p : ℤ) ∣ (c : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hc1, sub_self]
  have hz2 := dvd_sub_pow_of_dvd_sub hz 1
  have ha : ((c : ZMod (p ^ 2))) ^ p = 1 := by
    have : (((c : ℤ) ^ p - 1 : ℤ) : ZMod (p ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hz2
    push_cast at this
    exact sub_eq_zero.1 this
  have hS2 : ((S : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [hS] at hS2
  push_cast at hS2
  rw [ha] at hS2
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS2
  have := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff _ _).1 hS2)
  have h3 := hp.two_le
  nlinarith

theorem ax_ord {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 2 ≤ N) {M : ℕ} (hM : M ≠ 0) (R : ℕ) :
    ∃ l : ℕ, l ≠ 0 ∧ l.Coprime M ∧ p ^ R ∣ orderOf (N : ZMod l) := by
  have hc : 2 ≤ N ^ p ^ (R + M) := Nat.one_lt_pow (pow_ne_zero _ hp.ne_zero) hN
  obtain ⟨l, hl, hlp, hd⟩ := ax_prime hp hc
  haveI := Fact.mk hp
  haveI := Fact.mk hl
  have hS := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hS
  rw [← pow_mul, ← pow_succ] at hS
  have ho : orderOf (N : ZMod l) = p ^ (R + M + 1 + 1) := by
    refine orderOf_eq_prime_pow (fun h => ?_) ?_
    · rw [h] at hS
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
      exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 ((ZMod.natCast_eq_zero_iff _ _).1 hS))
    · have := mul_geom_sum ((N : ZMod l) ^ p ^ (R + M + 1)) p
      rw [hS, mul_zero, ← pow_mul, ← pow_succ] at this
      exact sub_eq_zero.1 this.symm
  have hle : orderOf (N : ZMod l) ≤ l := by
    have := orderOf_le_card_univ (x := (N : ZMod l))
    rwa [ZMod.card] at this
  have hlt : R + M + 1 + 1 < p ^ (R + M + 1 + 1) := Nat.lt_pow_self hp.one_lt
  refine ⟨l, hl.ne_zero, (Nat.coprime_of_lt_prime hM (by omega) hl), ho ▸ pow_dvd_pow p (by omega)⟩

theorem exists_units_zmod_independent_mod_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) {ι : Type} (S : Finset ι) (N : ι → ℕ) (hN : ∀ x ∈ S, 2 ≤ N x) {M : ℕ} (hM : M ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ n.Coprime M ∧ ∃ a : (ZMod n)ˣ, ∀ x ∈ S, ∀ u : (ZMod n)ˣ, (u : ZMod n) = N x →
      ∀ i j : ℤ, a ^ i * u ^ j = 1 → ((p ^ r : ℕ) : ℤ) ∣ i ∧ ((p ^ r : ℕ) : ℤ) ∣ j := by
  obtain ⟨k, hk, hkM, hk2⟩ := ax_ord hp (le_refl 2) (mul_ne_zero two_ne_zero hM) r
  haveI : NeZero k := ⟨hk⟩
  obtain ⟨e, c, hc, hec⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := Fintype.card (ZMod k)ˣ) Fintype.card_ne_zero p hp.ne_one
  have : ∀ x : S, ∃ l : ℕ, l ≠ 0 ∧ l.Coprime (k * M) ∧ p ^ (r + e) ∣ orderOf (N x : ZMod l) :=
    fun x => ax_ord hp (hN x x.2) (mul_ne_zero hk hM) _
  choose l hl0 hlc hlo using this
  have hL : (∏ x, l x).Coprime (k * M) := Nat.Coprime.prod_left fun x _ => hlc x
  have hkL : k.Coprime (∏ x, l x) := (Nat.Coprime.coprime_mul_right_right hL).symm
  obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hkL 2 1
  have hbc : b.Coprime (k * ∏ x, l x) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hb1.gcd_eq]; exact (Nat.Coprime.coprime_mul_right_right hkM).symm
    · rw [Nat.Coprime, hb2.gcd_eq]; simp
  refine ⟨k * ∏ x, l x, mul_ne_zero hk (Finset.prod_ne_zero_iff.2 fun x _ => hl0 x),
    Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left_right hkM) (Nat.Coprime.coprime_mul_left_right hL),
    ZMod.unitOfCoprime b hbc, fun x hx u hu i j h => ?_⟩
  have hd : l ⟨x, hx⟩ ∣ ∏ x, l x := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have hj : ((p ^ (r + e) : ℕ) : ℤ) ∣ j := by
    have hd' := hd.mul_left k
    have h1 := congrArg (ZMod.unitsMap hd') h
    have h2 : ZMod.unitsMap hd' (ZMod.unitOfCoprime b hbc) = 1 := by
      ext
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd', Units.val_one, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (hb2.of_dvd hd)
    rw [map_mul, map_zpow, map_zpow, map_one, h2, one_zpow, one_mul, ← orderOf_dvd_iff_zpow_eq_one, ← orderOf_units,
      ZMod.unitsMap_val, hu, ZMod.cast_natCast hd'] at h1
    exact (Int.natCast_dvd_natCast.2 (hlo ⟨x, hx⟩)).trans h1
  refine ⟨?_, (Int.natCast_dvd_natCast.2 (pow_dvd_pow p (by omega))).trans hj⟩
  have hd' : k ∣ k * ∏ x, l x := dvd_mul_right _ _
  have h1 := congrArg (fun y => ZMod.unitsMap hd' y ^ (c : ℤ)) h
  have h2 : ZMod.unitsMap hd' u ^ (j * c) = 1 := by
    obtain ⟨j', rfl⟩ := hj
    rw [← orderOf_dvd_iff_zpow_eq_one]
    refine (Int.natCast_dvd_natCast.2 orderOf_dvd_card).trans ?_
    rw [hec]
    exact ⟨p ^ r * j', by push_cast; ring⟩
  simp only [map_mul, map_zpow, map_one, mul_zpow, ← zpow_mul, h2, one_zpow, mul_one] at h1
  rw [← orderOf_dvd_iff_zpow_eq_one, ← orderOf_units, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd',
    (ZMod.natCast_eq_natCast_iff _ _ _).2 hb1] at h1
  have h3 := (Int.natCast_dvd_natCast.2 hk2).trans h1
  exact IsCoprime.dvd_of_dvd_mul_right (Nat.isCoprime_iff_coprime.2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hc).pow_left r)) h3

end ProPGrothendieck.MeasureValuedCocycles
