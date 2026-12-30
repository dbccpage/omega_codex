import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.AuxiliaryPrimesNoncongruent
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.Q.OddOrderAuxiliaryPrime
open DworkFamily.F.FrobeniusOrderModulo DworkFamily.F.FrobeniusOnRadicals DworkFamily.Q.KummerCyclotomicElements

theorem e_ex (hC : CharactersWithLocalConditions.Chebotarev) {n p : ℕ} (W : ℕ) (hn : n.Prime) (hn2 : n ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ n ∣ e - 1 ∧ Odd (orderOf (p : ZMod e)) ∧ (orderOf (p : ZMod e)).Coprime n := by
  have nodd : Odd n := hn.odd_of_ne_two hn2
  have pod : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨m, hmd⟩ : ∃ m, m = n * p := ⟨_, rfl⟩
  have hm : Odd m := hmd ▸ nodd.mul pod
  have m0 : 0 < m := hm.pos
  have dnm : n ∣ m := hmd ▸ Dvd.intro _ rfl
  have dpm : p ∣ m := hmd ▸ Dvd.intro_left _ rfl
  have hm1 : 1 < m := lt_of_lt_of_le hn.one_lt (Nat.le_of_dvd m0 dnm)
  obtain ⟨t, ct, t2, tm, -⟩ := exists_coprime_three_congruences (w := 2) (R := 1) (by norm_num) hm one_pos (Nat.coprime_one_left _)
  have M0 : 0 < 2 ^ (2 + 1) * m ^ 2 * 1 := by positivity
  have dmM : m ∣ 2 ^ (2 + 1) * m ^ 2 * 1 := ((dvd_pow_self m two_ne_zero).mul_left _).mul_right 1
  have dpm2 : p ∣ m ^ 2 := dpm.trans (dvd_pow_self m two_ne_zero)
  have d4 : 4 ∣ 2 ^ (2 + 1) := by norm_num
  have d4' : 4 ∣ 2 ^ 2 := by norm_num
  have h4 : 4 * p ∣ 2 ^ (2 + 1) * m ^ 2 * 1 := (mul_dvd_mul d4 dpm2).mul_right 1
  have c4p : Nat.Coprime 4 p := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 pod)
    simpa using this
  have ht : t ≡ 1 [MOD 4 * p] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul c4p).1 ⟨?_, ?_⟩
    · exact (t2.of_dvd d4).trans ((Nat.modEq_zero_iff_dvd.2 d4').add_left 1)
    · exact (tm.of_dvd dpm2).trans ((Nat.modEq_zero_iff_dvd.2 dpm).add_left 1)
  obtain ⟨e, he, eW, c1, c2, c3⟩ := e_two hC (W + m + 5) (ω := 1) 1 (Or.inl rfl) hp hp2 M0 hm hm1 dmM h4 ht ct (one_pow m)
  have e2 : e ≡ 1 + 2 ^ 2 [MOD 2 ^ 2 * 2] := by
    rw [← pow_succ]
    exact (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro _ rfl) 1)).trans t2
  have em : e ≡ 1 + m [MOD m * m] := by
    rw [← sq]
    exact (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) 1)).trans tm
  obtain ⟨k, hk, k1⟩ := k_of m0 (by omega) em
  obtain ⟨x, hx, x1⟩ := k_of (by positivity : 0 < 2 ^ 2) (by omega) e2
  have ck : k.Coprime m := by
    rw [Nat.Coprime, k1.gcd_eq]
    simp
  have xo : Odd x := Nat.odd_iff.2 (by simpa [Nat.ModEq] using x1)
  have pk : (p : ZMod e) ^ (k * 1) = 1 := (c2 k hk 1).2 (by simp)
  have px : (p : ZMod e) ^ (x * 1) = 1 := (c3 x (by rw [hx]; norm_num) 1).2 (by simp)
  have dk : orderOf (p : ZMod e) ∣ k := orderOf_dvd_of_pow_eq_one (by simpa using pk)
  have dx : orderOf (p : ZMod e) ∣ x := orderOf_dvd_of_pow_eq_one (by simpa using px)
  refine ⟨e, he, by omega, ?_, Odd.of_dvd_nat xo dx, Nat.Coprime.coprime_dvd_left dk (Nat.Coprime.coprime_dvd_right dnm ck)⟩
  rw [hk]
  exact dnm.mul_right k

end DworkFamily.Q.OddOrderAuxiliaryPrime
namespace DworkFamily.Q
open DworkFamily.Q.KummerCyclotomicElements DworkFamily.Q.OddOrderAuxiliaryPrime

theorem modulus_choice_congruent (hC : CharactersWithLocalConditions.Chebotarev) : DworkFamily.Q.ModulusChoiceCongruent := by
  intro n p a B hn hn2 hp hpn hp2 a0 hna
  obtain ⟨e, he, eB, dn, fod, cfn⟩ := e_ex hC (B + n + p + 3) hn hn2 hp hp2
  obtain ⟨e3, he3, eW, dn3, da, -⟩ := e3_ex (a := n * a) hC (B + n + e + p + 3) hn hn2 hp hp2 (Nat.mul_pos hn.pos a0)
  have n2 := hn.two_le
  obtain ⟨x1, o1⟩ := ord_ex he hn dn
  obtain ⟨x3, o3⟩ := ord_ex he3 hn dn3
  have ne : e ≠ e3 := by omega
  have c : e.Coprime e3 := (Nat.coprime_primes he he3).2 ne
  obtain ⟨u, u1, u3⟩ := Nat.chineseRemainder c x1 x3
  have v1 : (u : ZMod e) = x1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 u1
  have v3 : (u : ZMod e3) = x3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 u3
  have w1 : orderOf (u : ZMod e) = n := by rw [v1, o1]
  have w3 : orderOf (u : ZMod e3) = n := by rw [v3, o3]
  have : Fact e.Prime := ⟨he⟩
  have : Fact e3.Prime := ⟨he3⟩
  have : Fact n.Prime := ⟨hn⟩
  have : Fact (2 < e) := ⟨by omega⟩
  have : NeZero (e * e3) := ⟨Nat.mul_ne_zero he.ne_zero he3.ne_zero⟩
  have l1 : ∀ k : ℕ, pl e e3 (k : ZMod (e * e3)) = k := fun k => map_natCast _ k
  have l3 : ∀ k : ℕ, pr e e3 (k : ZMod (e * e3)) = k := fun k => map_natCast _ k
  have un : ((u : ZMod (e * e3))) ^ n = 1 := by
    refine inj c ?_ ?_
    · rw [map_pow, map_one, l1, ← w1]
      exact pow_orderOf_eq_one _
    · rw [map_pow, map_one, l3, ← w3]
      exact pow_orderOf_eq_one _
  have oN : orderOf (u : ZMod (e * e3)) = n := by
    refine orderOf_eq_prime un fun h => ?_
    have h1 : (u : ZMod e) = 1 := by rw [← l1, h, map_one]
    rw [h1, orderOf_one] at w1
    omega
  have nj : ∀ {q : ℕ} [Fact q.Prime], orderOf (u : ZMod q) = n → ∀ j, 0 < j → j < n →
      IsUnit ((1 : ZMod q) - (u : ZMod q) ^ j) := fun {q} _ w j j0 jn => by
    refine IsUnit.mk0 _ fun h => ?_
    have h1 : (u : ZMod q) ^ j = 1 := (sub_eq_zero.1 h).symm
    have := Nat.le_of_dvd j0 (w ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  have eod : Odd e := he.odd_of_ne_two (by omega)
  have hoddExponent : Odd e3 := he3.odd_of_ne_two (by omega)
  have par : Par (e * e3) n u := by
    refine ⟨eod.mul hoddExponent, ?_, hn, hn2, oN, fun j j0 jn => ?_⟩
    · have : 1 ≤ e3 := he3.one_lt.le
      nlinarith
    · refine unit ?_ ?_
      · rw [map_sub, map_one, map_pow, l1]
        exact nj w1 j j0 jn
      · rw [map_sub, map_one, map_pow, l3]
        exact nj w3 j j0 jn
  set f1 := orderOf (p : ZMod e) with hf1
  set f3 := orderOf (p : ZMod e3) with hf3
  have pf : (p : ZMod e) ^ f1 = 1 := pow_orderOf_eq_one _
  have un1 : (u : ZMod e) ^ n = 1 := by
    rw [← w1]
    exact pow_orderOf_eq_one _
  have hI : ∀ i j : ℕ, (p : ZMod e) ^ i = (u : ZMod e) ^ j → (p : ZMod e) ^ i = 1 := fun i j h => by
    have g1 : orderOf ((p : ZMod e) ^ i) ∣ f1 :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, pf, one_pow])
    have g2 : orderOf ((p : ZMod e) ^ i) ∣ n :=
      orderOf_dvd_of_pow_eq_one (by rw [h, ← pow_mul, mul_comm, pow_mul, un1, one_pow])
    have g3 := Nat.dvd_gcd g1 g2
    rw [cfn] at g3
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 g3)
  have hM : ∀ i j : ℕ, (p : ZMod e) ^ i * (u : ZMod e) ^ j ≠ -1 := fun i j h => by
    have g := congrArg (· ^ (f1 * n)) h
    have g1 : ((p : ZMod e) ^ i * (u : ZMod e) ^ j) ^ (f1 * n) = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show i * (f1 * n) = f1 * (i * n) by ring,
        show j * (f1 * n) = n * (j * f1) by ring, pow_mul _ f1, pow_mul _ n, pf, un1, one_pow, one_pow, one_mul]
    have g2 : (-1 : ZMod e) ^ (f1 * n) = -1 := (fod.mul (hn.odd_of_ne_two hn2)).neg_one_pow
    simp only [g1, g2] at g
    exact ZMod.neg_one_ne_one g.symm
  have hN : ∀ i j : ℕ, (p : ZMod (e * e3)) ^ i = (u : ZMod (e * e3)) ^ j → (p : ZMod (e * e3)) ^ i = 1 := fun i j h => by
    have h1 := congrArg (pl e e3) h
    rw [map_pow, map_pow, l1, l1] at h1
    have q := hI i j h1
    rw [q] at h1
    have d : n ∣ j := w1 ▸ orderOf_dvd_of_pow_eq_one h1.symm
    rw [h, ← oN] at *
    exact orderOf_dvd_iff_pow_eq_one.1 d
  have hpowModEqOne : (p : ZMod (e * e3)) ^ orderOf (p : ZMod (e * e3)) = 1 := pow_orderOf_eq_one _
  have d3 : f3 ∣ orderOf (p : ZMod (e * e3)) := orderOf_dvd_of_pow_eq_one (by
    have := congrArg (pr e e3) hpowModEqOne
    rwa [map_pow, map_one, l3] at this)
  refine ⟨e, e3, u, he, he3, by omega, by omega, ne, by omega, by omega, par, w1, ?_, hM, hI, hN, da.trans d3⟩
  intro h
  rcases hn.dvd_mul.1 h with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hn he).1 h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hn he3).1 h
    omega

end DworkFamily.Q
