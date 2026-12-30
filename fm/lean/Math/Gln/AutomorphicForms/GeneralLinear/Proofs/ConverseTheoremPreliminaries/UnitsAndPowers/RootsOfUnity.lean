import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters

open NumberField IsDedekindDomain

namespace GeneralLinearForms.Proofs₂.UnitRootOfUnityCongruence

theorem rootOfUnity_eq_one_of_mod_three_five {R : Type*} [CommRing R] [IsDomain R] (w : Rˣ) (hw : IsOfFinOrder w)
    (I J : Ideal R) [I.IsPrime] [J.IsPrime] (h3 : ((3 : ℕ) : R) ∈ I) (h5 : ((5 : ℕ) : R) ∈ J)
    (hwI : Ideal.Quotient.mk I (w : R) = 1) (hwJ : Ideal.Quotient.mk J (w : R) = 1) : w = 1 := by
  by_contra hne
  set n := orderOf w with hn
  have hn0 : n ≠ 0 := (IsOfFinOrder.orderOf_pos hw).ne'
  have hn1 : n ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  set p := n.minFac with hp
  have pp : p.Prime := Nat.minFac_prime hn1
  set η := w ^ (n / p) with hη
  have hηo : orderOf η = p := orderOf_pow_orderOf_div hn0 (Nat.minFac_dvd n)
  have hη1 : (η : R) ≠ 1 := by
    intro h
    have : η = 1 := Units.ext h
    rw [this, orderOf_one] at hηo
    exact pp.one_lt.ne hηo
  have hηp : (η : R) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hηo, pow_orderOf_eq_one, Units.val_one]
  have hsum : (∑ i ∈ Finset.range p, (η : R) ^ i) = 0 := by
    have h := geom_sum_mul (η : R) p
    rw [hηp, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hη1)
  have key : ∀ (L : Ideal R), Ideal.Quotient.mk L (w : R) = 1 → ((p : ℕ) : R ⧸ L) = 0 := by
    intro L hL
    have hηL : Ideal.Quotient.mk L (η : R) = 1 := by
      rw [hη, Units.val_pow_eq_pow_val, map_pow, hL, one_pow]
    have := congrArg (Ideal.Quotient.mk L) hsum
    rw [map_sum, map_zero] at this
    simp only [map_pow, hηL, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact this
  have cop : ∀ (L : Ideal R) [L.IsPrime] (q : ℕ), q.Prime → ((q : ℕ) : R) ∈ L →
      Ideal.Quotient.mk L (w : R) = 1 → p = q := by
    intro L _ q hq hqL hL
    by_contra hpq
    have hc : Nat.Coprime p q := (Nat.coprime_primes pp hq).mpr hpq
    have hz : IsCoprime ((p : ℤ)) ((q : ℤ)) := Nat.isCoprime_iff_coprime.mpr hc
    have hz' := hz.map (Int.castRingHom (R ⧸ L))
    simp only [eq_intCast, Int.cast_natCast] at hz'
    have hq0 : ((q : ℕ) : R ⧸ L) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk L), Ideal.Quotient.eq_zero_iff_mem]; exact hqL
    rw [key L hL, hq0, isCoprime_zero_left] at hz'
    exact not_isUnit_zero hz'
  have e3 := cop I 3 Nat.prime_three h3 hwI
  have e5 := cop J 5 (by norm_num) h5 hwJ
  omega

end GeneralLinearForms.Proofs₂.UnitRootOfUnityCongruence
