import Gln.ForMathlib.NumberTheory.NumberField.PrimesAbove

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain
open Rat.HeightOneSpectrum (primesEquiv)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem asIdeal_primesEquiv_symm (p : Nat.Primes) :
    ((primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal = Ideal.span {((p : ℕ) : 𝓞 ℚ)} := by
  change ((Ideal.span {((p : ℕ) : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

theorem absNorm_primesEquiv_symm (p : Nat.Primes) : Ideal.absNorm ((primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal = p := by
  rw [asIdeal_primesEquiv_symm, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem natCast_mem_primesEquiv_symm (p : Nat.Primes) : ((p : ℕ) : 𝓞 ℚ) ∈ ((primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal :=
  (asIdeal_primesEquiv_symm p).ge (Ideal.mem_span_singleton_self _)

theorem eq_primesEquiv_symm_of_natCast_mem {p : ℕ} (hp : p.Prime) (v : NonzeroPrime ℚ) (h : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v = (primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩ :=
  HeightOneSpectrum.ext (((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).isMaximal.eq_of_le v.isPrime.ne_top
    ((asIdeal_primesEquiv_symm ⟨p, hp⟩).le.trans ((Ideal.span_singleton_le_iff_mem _).2 h))).symm

theorem rat_asIdeal_eq_span_and_absNorm_eq (p : ℕ) (hp : p.Prime) (v : NonzeroPrime ℚ) (h : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} ∧ Ideal.absNorm v.asIdeal = p := by
  rw [eq_primesEquiv_symm_of_natCast_mem hp v h]
  exact ⟨asIdeal_primesEquiv_symm ⟨p, hp⟩, absNorm_primesEquiv_symm ⟨p, hp⟩⟩

theorem rat_asIdeal_eq_span_absNorm (v : NonzeroPrime ℚ) : v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ)} := by
  obtain ⟨p, rfl⟩ := (primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  rw [absNorm_primesEquiv_symm, asIdeal_primesEquiv_symm]

theorem rat_prime_natCast (p : ℕ) (hp : p.Prime) : Prime (p : 𝓞 ℚ) :=
  Ideal.prime_span_singleton_iff.1 (asIdeal_primesEquiv_symm ⟨p, hp⟩ ▸ ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).prime)

theorem rat_exists_eq_span_natCast (m : Ideal (𝓞 ℚ)) (hm : m ≠ ⊥) : ∃ c : ℕ, 0 < c ∧ m = Ideal.span {(c : 𝓞 ℚ)} := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  obtain ⟨g, rfl⟩ := (IsPrincipalIdealRing.principal m).principal
  obtain ⟨z, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective g
  rw [eq_intCast] at hm ⊢
  refine ⟨z.natAbs, Int.natAbs_pos.2 ?_, ?_⟩
  · rintro rfl; simp at hm
  · change Ideal.span _ = _
    rcases Int.natAbs_eq z with h | h
    · nth_rewrite 1 [h]; simp
    · nth_rewrite 1 [h]; rw [Int.cast_neg, Ideal.span_singleton_neg]; simp

theorem natCast_mem_asIdeal_iff_under_eq (p : ℕ) (hp : p.Prime) (v : NonzeroPrime ℚ) (h : (p : 𝓞 ℚ) ∈ v.asIdeal) (w : NonzeroPrime K) :
    (p : 𝓞 K) ∈ w.asIdeal ↔ w.under (𝓞 ℚ) = v := by
  have e : (p : 𝓞 K) ∈ w.asIdeal ↔ (p : 𝓞 ℚ) ∈ (w.under (𝓞 ℚ)).asIdeal := by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_under, map_natCast]
  rw [e]
  constructor
  · intro h'
    exact HeightOneSpectrum.ext ((rat_asIdeal_eq_span_and_absNorm_eq p hp _ h').1.trans (rat_asIdeal_eq_span_and_absNorm_eq p hp _ h).1.symm)
  · rintro rfl; exact h

theorem setOf_isPrime_and_natCast_mem_eq_image (p : ℕ) (hp : p.Prime) (v : NonzeroPrime ℚ) (h : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    {P : Ideal (𝓞 K) | P.IsPrime ∧ (p : 𝓞 K) ∈ P} =
      (fun w : NonzeroPrime K => w.asIdeal) '' {w : NonzeroPrime K | w.under (𝓞 ℚ) = v} := by
  ext P
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨P, h1, P.ne_bot_iff.2 ⟨_, h2, Nat.cast_ne_zero.2 hp.ne_zero⟩⟩,
      (natCast_mem_asIdeal_iff_under_eq p hp v h _).mp h2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.isPrime, (natCast_mem_asIdeal_iff_under_eq p hp v h _).mpr hw⟩

theorem log_absNorm_eq_inertiaDeg (p : ℕ) (hp : p.Prime) (v : NonzeroPrime ℚ) (h : (p : 𝓞 ℚ) ∈ v.asIdeal) (w : NonzeroPrime K)
    (hw : w.under (𝓞 ℚ) = v) :
    Nat.log p (Ideal.absNorm w.asIdeal) = w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have := primeNorm_eq_under_pow_inertiaDeg (K := ℚ) w
  rw [hw, primeNorm, primeNorm, (rat_asIdeal_eq_span_and_absNorm_eq p hp v h).2] at this
  have h2 : Ideal.absNorm w.asIdeal = p ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := by exact_mod_cast this
  rw [h2, Nat.log_pow hp.one_lt]

theorem not_dvd_natAbs_discr_of_isUnramifiedIn (p : ℕ) (hp : p.Prime) (v : NonzeroPrime ℚ) (h : (p : 𝓞 ℚ) ∈ v.asIdeal) (hu : Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal) :
    ¬ p ∣ (discr K).natAbs := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [← Int.natCast_dvd, not_dvd_discr_iff_forall_mem K (𝓞 K) hp']
  intro P hP hpP
  have hpP' : (p : 𝓞 K) ∈ P := by simpa using hpP
  have hb := (natCast_mem_asIdeal_iff_under_eq p hp v h
    ⟨P, hP, P.ne_bot_iff.2 ⟨_, hpP', Nat.cast_ne_zero.2 hp.ne_zero⟩⟩).mp hpP'
  have h1 : P.ramificationIdx (𝓞 ℚ) = 1 := isUnramifiedIn_iff.1 hu _ hb
  have hv := v.isPrime
  have hvm := v.isMaximal
  have hl : P.LiesOver v.asIdeal := ⟨by rw [← hb]; rfl⟩
  have h2 : Algebra.IsUnramifiedAt (𝓞 ℚ) P := Ideal.ramificationIdx_eq_one_iff.mp h1
  have h3 : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (not_dvd_discr_iff_forall_mem ℚ (𝓞 ℚ) hp').mp
      (by rw [Rat.numberField_discr]; exact hp'.not_dvd_one) _ hv (by simpa using h)
  exact Algebra.IsUnramifiedAt.comp v.asIdeal P

end AlgebraicNumberTheory
