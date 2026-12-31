import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.HermiteTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.HermiteTheorem.Different

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

theorem under_int_eq_span_of_prime_mem (p : ℕ) (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (h : (p : 𝓞 K) ∈ P) : P.under ℤ = Ideal.span {(p : ℤ)} :=
  (((Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
    (by simpa using h)).1).symm

theorem emult_le [IsGalois ℚ K] (p n : ℕ) (hp : p.Prime) (hn : Module.finrank ℚ K ≤ n)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (h : (p : 𝓞 K) ∈ P) :
    emultiplicity P (differentIdeal ℤ (𝓞 K)) ≤
      emultiplicity P (Ideal.span {((p ^ n : ℕ) : 𝓞 K)}) := by
  by_contra H
  rw [not_le] at H
  apply span_natCast_not_dvd_differentIdeal (K := K) (p ^ n) (hn.trans_lt (Nat.lt_pow_self hp.one_lt))
  have h0 : Ideal.span {((p ^ n : ℕ) : 𝓞 K)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast pow_ne_zero n hp.ne_zero
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le h0]
  intro Q hQ
  have hQ' : Q.IsPrime := Ideal.isPrime_of_prime hQ
  by_cases hd : Q ∣ Ideal.span {((p ^ n : ℕ) : 𝓞 K)}
  · rw [Ideal.dvd_span_singleton, Nat.cast_pow] at hd
    have hq := hQ'.mem_of_pow_mem _ hd
    obtain ⟨σ, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 K) (K ≃ₐ[ℚ] K) P Q
      ((under_int_eq_span_of_prime_mem p hp P hP h).trans (under_int_eq_span_of_prime_mem p hp Q hQ' hq).symm)
    rw [emult_smul σ P _ (smul_span_natCast_ringOfIntegers _ σ), emult_smul σ P _ (smul_diff σ)]
    exact H.le
  · rw [emultiplicity_eq_zero.mpr hd]
    exact zero_le

theorem not_dvd_of_inertia [IsGalois ℚ K] (Q : Ideal (𝓞 K)) (hQ : Q.IsPrime) (h0 : Q ≠ ⊥)
    (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ a : 𝓞 K, σ • a - a ∈ Q) → σ = 1) :
    ¬ Q ∣ differentIdeal ℤ (𝓞 K) := by
  have hm : Q.IsMaximal := hQ.isMaximal h0
  have hu : (Q.under ℤ).IsMaximal := inferInstance
  have hu0 : Q.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot h0
  have : Finite (ℤ ⧸ Q.under ℤ) := Ideal.finiteQuotientOfFreeOfNeBot _ hu0
  have : Finite (Q.under ℤ).ResidueField := inferInstance
  have hb : Q.inertia (K ≃ₐ[ℚ] K) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    exact h σ hσ
  have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := K ≃ₐ[ℚ] K) (Q.under ℤ) Q
  rw [hb, Subgroup.card_bot] at hc
  rw [not_dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under ℤ) _ (K ≃ₐ[ℚ] K), ← hc]

theorem differentIdeal_dvd_span_prod_pow [IsGalois ℚ K] (S : Finset ℕ) (n : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hn : Module.finrank ℚ K ≤ n) (hU : isUnramifiedOutside₂ S K) :
    differentIdeal ℤ (𝓞 K) ∣ Ideal.span {(((∏ p ∈ S, p) ^ n : ℕ) : 𝓞 K)} := by
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot]
  intro Q hQ
  have hQ' : Q.IsPrime := Ideal.isPrime_of_prime hQ
  by_cases hp : ∃ p ∈ S, (p : 𝓞 K) ∈ Q
  · obtain ⟨p, hpS, hp⟩ := hp
    refine (emult_le p n (hS p hpS) hn Q hQ' hp).trans (emultiplicity_le_emultiplicity_of_dvd_right ?_)
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
    exact Nat.cast_dvd_cast (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hpS) n)
  · push Not at hp
    rw [emultiplicity_eq_zero.mpr
      (not_dvd_of_inertia Q hQ' hQ.ne_zero (hU Q hQ' hQ.ne_zero hp))]
    exact zero_le

theorem abs_discr_le_of_isUnramifiedOutside [IsGalois ℚ K] (S : Finset ℕ) (n : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hn : Module.finrank ℚ K ≤ n) (hU : isUnramifiedOutside₂ S K) :
    |discr K| ≤ ((((∏ p ∈ S, p) ^ n) ^ n : ℕ) : ℤ) := by
  have hpos : 0 < (∏ p ∈ S, p) ^ n := pow_pos (Finset.prod_pos fun p hp => (hS p hp).pos) n
  have h := map_dvd Ideal.absNorm (differentIdeal_dvd_span_prod_pow S n hS hn hU)
  rw [absNorm_differentIdeal K, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
  rw [Int.abs_eq_natAbs, Nat.cast_le]
  exact (Nat.le_of_dvd (pow_pos hpos _) h).trans (Nat.pow_le_pow_right hpos hn)

theorem hermiteFiniteness_holds : HermiteFiniteness := by
  intro A _ _ S n hS
  refine (NumberField.finite_of_discr_bdd A (((∏ p ∈ S, p) ^ n) ^ n)).subset ?_
  rintro K ⟨h1, h2, h3⟩
  have : NumberField K := @NumberField.mk _ _ inferInstance K.prop
  exact abs_discr_le_of_isUnramifiedOutside (K := K) S n hS h2 h3

end AbsoluteGrothendieck.FrobeniusInertiaGalois
