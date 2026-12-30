import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Cyclotomic
open Polynomial NumberField

theorem dvd_natCast {R : Type} [CommRing R] {d p : ℕ} (hd : 0 < d) (hp : 1 < p) {q : R[X]}
    (h : q ∣ X ^ d - 1) (h' : q ∣ cyclotomic (d * p) R) : q ∣ p := by
  obtain ⟨r, hr⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R
    (Nat.mem_properDivisors.2 ⟨dvd_mul_right d p, lt_mul_of_one_lt_right hd hp⟩)
  rw [pow_mul, ← mul_geom_sum, mul_assoc] at hr
  have hq := h'.trans ⟨r, (monic_X_pow_sub_C (1 : R) hd.ne').isRegular.left hr⟩
  simpa using (dvd_geom_sum₂_iff_of_dvd_sub (n := p) h).1 (by simpa using hq)

theorem irreducible_of_residue {R κ : Type} [CommRing R] [IsDomain R] [Field κ] (f : R →+* κ)
    {p n : ℕ} [hp : Fact p.Prime] [CharP κ p] (hf : (p : R) ∉ RingHom.ker f ^ 2) (hn : ¬ p ∣ n)
    (h : Irreducible (cyclotomic n κ)) (m : ℕ) : Irreducible (cyclotomic (p ^ m * n) R) := by
  obtain _ | m := m
  · exact (cyclotomic.monic _ R).irreducible_of_irreducible_map f _ (by simpa using h)
  let _ := f.toAlgebra
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun e => hn (e ▸ dvd_zero p)
  have hp0 := hp.out.pos
  have hm := cyclotomic.monic (p ^ (m + 1) * n) R
  refine generalizedEisenstein (K := κ) (p := p ^ (m + 1) - p ^ m) (by simpa using h)
    (cyclotomic.monic n R) hm.isPrimitive ?_ (by simp [hm.leadingCoeff]) ?_ fun e => ?_
  · rw [natDegree_cyclotomic, Nat.totient_pos]
    positivity
  · simpa [hm.leadingCoeff] using cyclotomic_mul_prime_pow_eq κ hn m.succ_pos
  rw [map_modByMonic _ (cyclotomic.monic n R), map_cyclotomic, map_cyclotomic,
    modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _), pow_succ p, mul_right_comm] at e
  have hd := dvd_natCast (by positivity) hp.out.one_lt
    ((cyclotomic.dvd_X_pow_sub_one n _).trans (dvd_pow_sub_one_of_dvd (dvd_mul_left _ _))) e
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at hf
  have := nontrivial_of_ne _ _ hf
  exact (cyclotomic.monic n _).not_dvd_of_natDegree_lt (C_ne_zero.2 hf)
    (by simpa [natDegree_cyclotomic] using hn0) hd

theorem irreducible_padic {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n)
    (h : orderOf (p : ZMod n) = n.totient) (m : ℕ) :
    Irreducible (cyclotomic (n * p ^ m) ℚ_[p]) := by
  rw [mul_comm, ← map_cyclotomic _ (algebraMap ℤ_[p] ℚ_[p]),
    ← (cyclotomic.monic _ _).irreducible_iff_irreducible_map_fraction_map]
  refine irreducible_of_residue PadicInt.toZMod ?_ hn
    (ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hn dvd_rfl ?_) m
  · rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, sq]
    exact fun e => PadicInt.irreducible_p.not_isUnit (PadicInt.irreducible_p.squarefree _ e)
  · rw [natDegree_cyclotomic, ← orderOf_units, ZMod.coe_unitOfCoprime, h]

theorem irreducible_of_not_dvd_discr (K : Type) [Field K] [NumberField K] {ℓ : ℕ}
    [hℓ : Fact ℓ.Prime] (h : ¬ (ℓ : ℤ) ∣ discr K) (a : ℕ) : Irreducible (cyclotomic (ℓ ^ a) K) := by
  obtain ⟨P, _, _⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {(ℓ : ℤ)})
  have hP (z : ℤ) : (ℓ : ℤ) ∣ z ↔ (z : 𝓞 K) ∈ P :=
    Ideal.mem_span_singleton.symm.trans (Ideal.mem_of_liesOver P _ z)
  let _ := Ideal.Quotient.field P
  have : CharP (𝓞 K ⧸ P) ℓ := (CharP.charP_iff_prime_eq_zero hℓ.out).2
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 ((hP ℓ).1 dvd_rfl))
  rw [← mul_one (ℓ ^ a), ← map_cyclotomic _ (algebraMap (𝓞 K) K),
    ← (cyclotomic.monic _ _).irreducible_iff_irreducible_map_fraction_map]
  refine irreducible_of_residue (Ideal.Quotient.mk P) (fun e => h ((hP _).2 ?_))
    hℓ.out.not_dvd_one (by simpa using irreducible_X_sub_C (1 : 𝓞 K ⧸ P)) a
  have hd := pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(ℓ : ℤ)}) P 2
    (by simpa using hℓ.out.ne_zero) (by simpa [Ideal.map_span] using e)
  simpa using Ideal.le_of_dvd hd (discr_mem_differentIdeal K (𝓞 K))

theorem orderOf_eq_totient {ℓ q : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hq : q.Coprime ℓ)
    (h : (ℓ ^ 2).totient ∣ orderOf (q : ZMod (ℓ ^ 2))) (a : ℕ) :
    orderOf (q : ZMod (ℓ ^ a)) = (ℓ ^ a).totient := by
  have key (a k : ℕ) : orderOf (q : ZMod (ℓ ^ a)) ∣ k ↔ (ℓ : ℤ) ^ a ∣ q ^ k - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow ℓ, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [sub_eq_zero]
  have euler (a : ℕ) : (ℓ : ℤ) ^ a ∣ q ^ (ℓ ^ a).totient - 1 := by
    simpa using (Nat.ModEq.pow_totient (hq.pow_right a)).symm.dvd
  refine Nat.dvd_antisymm ((key _ _).2 (euler a)) ?_
  obtain _ | a := a
  · simp
  have hc : ℓ.Coprime (ℓ - 1) := (Nat.coprime_self_sub_right hℓ.pos).2 ℓ.coprime_one_right
  rw [Nat.totient_prime_pow_succ hℓ] at h ⊢
  rw [pow_one] at h
  refine (hc.pow_left a).mul_dvd_of_dvd_of_dvd ?_ (Nat.dvd_of_mul_dvd_mul_left hℓ.pos ?_)
  · obtain ⟨b, hb⟩ := euler 1
    rw [pow_one, pow_one, Nat.totient_prime hℓ] at hb
    have hb' : ¬ (ℓ : ℤ) ∣ b := fun e => hℓ.coprime_iff_not_dvd.1 hc <|
      (dvd_of_mul_right_dvd h).trans ((key _ _).2 (by rw [hb, sq]; exact mul_dvd_mul_left _ e))
    have e : (q : ZMod (ℓ ^ (a + 1))) ^ (ℓ - 1) = 1 + ℓ * b := by
      simpa using congrArg (Int.cast (R := ZMod (ℓ ^ (a + 1)))) (sub_eq_iff_eq_add'.1 hb)
    rw [← ZMod.orderOf_one_add_mul_prime hℓ h2 b hb' a, ← e]
    exact orderOf_pow_dvd _
  · refine h.trans ((key _ _).2 ?_)
    simpa [pow_mul'] using
      dvd_sub_pow_of_dvd_sub ((dvd_pow_self _ a.succ_ne_zero).trans ((key (a + 1) _).1 dvd_rfl)) 1

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Cyclotomic
