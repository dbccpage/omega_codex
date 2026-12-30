import Mathlib

open Matrix Filter Topology Fintype NumberField
noncomputable section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace MumfordTateTateForms.N

theorem exists_unr (L : Type) [Field L] [NumberField L] : ∃ (p : ℕ) (I : Ideal (𝓞 L)), p.Prime ∧ I.IsMaximal ∧
    (p : 𝓞 L) ∈ I ∧ (p : 𝓞 L) ∉ I ^ 2 := by
  have hD : differentIdeal ℤ (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hc : (differentIdeal ℤ (𝓞 L)).comap (algebraMap ℤ (𝓞 L)) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hx0 hxD (Algebra.IsIntegral.isIntegral x)
  obtain ⟨m, hmD, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (m.natAbs + 1)
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro h
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hm0) (Int.natAbs_dvd_natAbs.2 h)
    simp at this
    omega
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  haveI : J.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral J (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))]
    exact bot_le)
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have : (p : ℤ) ∈ Q.under ℤ := by rw [hQc]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨p, Q, hp, hQ, hpQ, fun h2 => ?_⟩
  have hJ0 : J ≠ ⊥ := by simp [J, hp.ne_zero]
  have hP : Q ^ 2 ∣ J.map (algebraMap ℤ (𝓞 L)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    simpa using h2
  have hdv := pow_sub_one_dvd_differentIdeal_aux ℤ ℚ L Q two_ne_zero hJ0 hP
  rw [show 2 - 1 = 1 from rfl, pow_one, Ideal.dvd_iff_le] at hdv
  have : m ∈ Q.under ℤ := Ideal.mem_comap.2 (hdv (Ideal.mem_comap.1 hmD))
  rw [hQc, Ideal.mem_span_singleton] at this
  exact hpm this

theorem rat_unr (p : ℕ) (hp : p.Prime) : ∃ I : Ideal (𝓞 ℚ), I.IsMaximal ∧ (p : 𝓞 ℚ) ∈ I ∧ (p : 𝓞 ℚ) ∉ I ^ 2 ∧
    Nat.card (𝓞 ℚ ⧸ I) = p := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let f : 𝓞 ℚ →+* ℤ := e
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  haveI : J.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hmc : Ideal.map f (Ideal.comap f J) = J := Ideal.map_comap_of_surjective f e.surjective J
  refine ⟨Ideal.comap f J, Ideal.comap_isMaximal_of_surjective f e.surjective, ?_, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  · intro h2
    have h3 := Ideal.mem_map_of_mem f h2
    rw [Ideal.map_pow, hmc, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_natCast] at h3
    have h4 : p ^ 2 ∣ p := by exact_mod_cast h3
    have h5 := Nat.le_of_dvd hp.pos h4
    have h6 := hp.two_le
    nlinarith
  · rw [Nat.card_congr ((Ideal.quotientEquiv (Ideal.comap f J) J e hmc.symm).toEquiv.trans
      (Int.quotientSpanNatEquivZMod p).toEquiv), Nat.card_zmod]

theorem prime_uniq {R : Type} [CommRing R] {I : Ideal R} (h : I ≠ ⊤) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : (p : R) ∈ I) (b : (q : R) ∈ I) : p = q := by
  by_contra hne
  have hc : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom R)
  simp only [map_natCast] at huv
  apply h
  rw [Ideal.eq_top_iff_one, ← huv]
  exact I.add_mem (I.mul_mem_left _ a) (I.mul_mem_left _ b)

end MumfordTateTateForms.N
