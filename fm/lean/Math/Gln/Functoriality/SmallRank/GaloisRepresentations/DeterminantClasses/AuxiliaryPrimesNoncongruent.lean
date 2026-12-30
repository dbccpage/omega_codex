import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.FrobeniusOnRadicals
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.PadicRootsOfUnity
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.Q.KummerCyclotomicElements

lemma ord_ex {e n : ℕ} (he : e.Prime) (hn : n.Prime) (h : n ∣ e - 1) : ∃ x : ℕ, orderOf (x : ZMod e) = n := by
  have : Fact e.Prime := ⟨he⟩
  have : Fact n.Prime := ⟨hn⟩
  have hc : n ∣ Nat.card (ZMod e)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    exact h
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' n hc
  refine ⟨((x : (ZMod e)ˣ) : ZMod e).val, ?_⟩
  rw [ZMod.natCast_zmod_val, orderOf_units]
  exact hx

abbrev pl (e e3 : ℕ) : ZMod (e * e3) →+* ZMod e := ZMod.castHom (Dvd.intro e3 rfl) (ZMod e)
abbrev pr (e e3 : ℕ) : ZMod (e * e3) →+* ZMod e3 := ZMod.castHom (Dvd.intro_left e rfl) (ZMod e3)

lemma inj {e e3 : ℕ} [NeZero (e * e3)] (c : e.Coprime e3) {y y' : ZMod (e * e3)} (h1 : pl e e3 y = pl e e3 y')
    (h2 : pr e e3 y = pr e e3 y') : y = y' := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_val, ← ZMod.natCast_val] at h1 h2
  have m := (Nat.modEq_and_modEq_iff_modEq_mul c).1
    ⟨(ZMod.natCast_eq_natCast_iff _ _ _).1 h1, (ZMod.natCast_eq_natCast_iff _ _ _).1 h2⟩
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 m
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this

lemma unit {e e3 : ℕ} [NeZero (e * e3)] {y : ZMod (e * e3)} (h1 : IsUnit (pl e e3 y)) (h2 : IsUnit (pr e e3 y)) :
    IsUnit y := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.isUnit_iff_coprime] at h1
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.isUnit_iff_coprime] at h2
  have := (ZMod.isUnit_iff_coprime y.val (e * e3)).2 (Nat.Coprime.mul_right h1 h2)
  rwa [ZMod.natCast_zmod_val] at this

end DworkFamily.Q.KummerCyclotomicElements
namespace DworkFamily.Q
open DworkFamily.Q.KummerCyclotomicElements

theorem modulus_choice_incongruent (hC : CharactersWithLocalConditions.Chebotarev) : DworkFamily.Q.ModulusChoiceIncongruent := by
  intro n p a B hn hn2 hp hpn hp2 a0 hna
  have hp1 : ¬ p ≡ 1 [MOD n] := fun h => hna (by simpa using h.pow a)
  obtain ⟨e, he, eB, e1, hpe, cop⟩ := DworkFamily.F.auxiliaryPrimeChoice_of_chebotarev hC n p (B + n + 3) hn hn2 hp hpn hp1
  obtain ⟨e3, he3, eW, dn3, da, dO⟩ := e3_ex hC (B + n + e + p + 3) hn hn2 hp hp2 a0
  have n2 := hn.two_le
  have dn : n ∣ e - 1 := (Nat.modEq_iff_dvd' (by omega)).1 e1.symm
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
  have cf2 : f1.Coprime 2 := Nat.Coprime.coprime_dvd_right ⟨n * (n - 1), by ring⟩ cop
  have cfn : f1.Coprime n := Nat.Coprime.coprime_dvd_right ⟨2 * (n - 1), by ring⟩ cop
  have cfm : f1.Coprime (n - 1) := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) cop
  have fod : Odd f1 := Nat.coprime_two_right.1 cf2
  have pf : (p : ZMod e) ^ f1 = 1 := pow_orderOf_eq_one _
  have pf3 : (p : ZMod e3) ^ f3 = 1 := pow_orderOf_eq_one _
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
  set f := orderOf (p : ZMod (e * e3)) with hf
  have hpowModEqOne : (p : ZMod (e * e3)) ^ f = 1 := pow_orderOf_eq_one _
  have d3 : f3 ∣ f := orderOf_dvd_of_pow_eq_one (by
    have := congrArg (pr e e3) hpowModEqOne
    rwa [map_pow, map_one, l3] at this)
  have dff : f ∣ f1 * f3 := orderOf_dvd_of_pow_eq_one (by
    refine inj c ?_ ?_
    · rw [map_pow, map_one, l1, pow_mul, pf, one_pow]
    · rw [map_pow, map_one, l3, mul_comm, pow_mul, pf3, one_pow])
  refine ⟨e, e3, u, he, he3, by omega, by omega, ne, hpe, by omega, par, w1, ?_, hM, hI, hN, da.trans d3, ?_⟩
  · intro h
    rcases hn.dvd_mul.1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hn he).1 h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hn he3).1 h
      omega
  · intro h
    have h' : ((p ^ f : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h'
    have p0 : (p : ZMod n) ≠ 0 := fun h0 => by
      have d := (ZMod.natCast_eq_zero_iff _ _).1 h0
      exact hpn ((Nat.prime_dvd_prime_iff_eq hn hp).1 d).symm
    have dn1 : orderOf (p : ZMod n) ∣ n - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one p0)
    have df : orderOf (p : ZMod n) ∣ f1 * f3 := (orderOf_dvd_of_pow_eq_one h').trans dff
    have co : Nat.Coprime (orderOf (p : ZMod n)) f1 := Nat.Coprime.coprime_dvd_left dn1 cfm.symm
    have d4 := dO _ (co.dvd_of_dvd_mul_left df) dn1
    have g : (p : ZMod n) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.1 d4
    refine hna ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)
    push_cast
    exact g

end DworkFamily.Q
