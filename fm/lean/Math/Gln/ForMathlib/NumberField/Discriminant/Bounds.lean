import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.NumberField.Discriminant.Different

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

section Relative

variable [Algebra K L]

variable (K L) in
@[fun_prop] theorem hasFiniteSupport_ramificationIdx_sub_one :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1 := by
  refine (HeightOneSpectrum.hasFiniteSupport_differentExponent K L).subset fun w ramified ↦ ?_
  simpa [w.differentExponent_eq_zero_iff, sub_eq_zero] using ramified

variable (K L) in
@[fun_prop] theorem hasFiniteSupport_valueGroupStep_under_sub :
    HasFiniteSupport fun w : Place L ↦ (w.under K).valueGroupStep - w.valueGroupStep := by
  simp only [Place.hasFiniteSupport_iff_comp_finite, Place.valueGroupStep_under, ← sub_one_mul]
  exact (hasFiniteSupport_ramificationIdx_sub_one K L).mul_left _

variable (K L) in
theorem placeAverage_valueGroupStep_under_sub_le :
    placeAverage (fun w : Place L ↦
    (w.under K).valueGroupStep - w.valueGroupStep) ≤ logRootDiscr L - logRootDiscr K := by
  rw [← placeAverage_differentSize]
  refine placeAverage_mono (Place.rec (by simp) fun w ↦ ?_)
  rw [Place.valueGroupStep_under, ← sub_one_mul, Place.differentSize, Place.divisorSize]
  exact mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add.2 (mod_cast w.ramificationIdx_le_differentExponent_add_one))
      (Place.valueGroupStep_nonneg _)

variable (K L) in
theorem logRootDiscr_le_add_primeAverage : logRootDiscr L ≤ logRootDiscr K +
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦ (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1) +
      6 * finrank K L := by
  let m := (finrank K L).lcmUpto
  have hensel (w : HeightOneSpectrum (𝓞 L)) :
      (w.differentExponent K : ℝ) ≤ w.asIdeal.ramificationIdx (𝓞 K) - 1 + w.ord (m : L) := by
    rw [sub_add_eq_add_sub, le_sub_iff_add_le]
    exact_mod_cast Int.add_one_le_iff.2 w.differentExponent_lt_add_ord_lcmUpto
  have chebyshev : log m ≤ 6 * finrank K L := by
    grw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)]
    gcongr
    linarith [log_four_eq, log_two_lt_d9]
  grw [logRootDiscr_eq_add_primeAverage K L, primeAverage_mono hensel, primeAverage_add,
    primeAverage_ord_natCast, chebyshev, add_assoc]

theorem logRootDiscr_le_of_unramified_of_not_dvd {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {N : ℕ} (hN : N ≠ 0)
    (unramified : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∉ S → ¬w.residueChar ∣ N →
      w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    logRootDiscr L ≤ logRootDiscr K + truncatedCount S + log N + 6 * finrank K L := by
  let T := {v : HeightOneSpectrum (𝓞 K) | v.residueChar ∣ N}
  have finite : ((S ∪ T).indicator fun _ ↦ (1 : ℝ)).HasFiniteSupport :=
    (hS.union (finite_setOf_residueChar_dvd hN)).subset Set.support_indicator_subset
  have tame_le : primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1) ≤ truncatedCount (S ∪ T) := by
    rw [truncatedCount_eq_primeAverage, ← primeAverage_under L finite]
    refine primeAverage_mono (fun w ↦ ?_) (hb := .fun_mul_right _ (finite_preimage_under L finite))
    by_cases mem : w.under (𝓞 K) ∈ S ∪ T
    · simp [mem]
    · simp [mem, unramified w (mt .inl mem) fun dvd ↦ mem (.inr (by simpa [T]))]
  have count_le : truncatedCount T ≤ log N :=
    truncatedCount_le_log_of_residueChar_dvd hN fun _ dvd ↦ dvd
  grw [logRootDiscr_le_add_primeAverage K L, tame_le, truncatedCount_union_le,
    count_le, ← add_assoc]

end Relative

variable (K) in
theorem dvd_discr_iff_exists_ramificationIdx_ne_one {p : ℕ} (hp : p.Prime) : (p : ℤ) ∣ discr K ↔
    ∃ v : HeightOneSpectrum (𝓞 K), v.residueChar = p ∧ v.asIdeal.ramificationIdx ℤ ≠ 1 := by
  have dvd_iff : (p : ℤ) ∣ discr K ↔
      ∃ (P : Ideal (𝓞 K)) (_ : P.IsPrime), (p : 𝓞 K) ∈ P ∧ P.ramificationIdx ℤ ≠ 1 := by
    simpa [Ideal.ramificationIdx_eq_one_iff] using
      (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.1 hp)).not
  simp only [dvd_iff, HeightOneSpectrum.residueChar_eq_iff _ hp]
  exact ⟨fun ⟨P, prime, mem, ramified⟩ ↦
      ⟨⟨P, prime, fun bot ↦ hp.ne_zero (by simpa [bot] using mem)⟩, mem, ramified⟩,
    fun ⟨v, mem, ramified⟩ ↦ ⟨v.asIdeal, v.isPrime, mem, ramified⟩⟩

variable (K) in
def IsUnramifiedOutside (N : ℕ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ N

variable {N : ℕ}

theorem isUnramifiedOutside_of_dvd (dvd : (discr K).natAbs ∣ N) : IsUnramifiedOutside K N :=
  fun _ _ dvd_discr ↦ (Int.natCast_dvd.1 dvd_discr).trans dvd

theorem IsUnramifiedOutside.radical (h : IsUnramifiedOutside K N) (hN : N ≠ 0) :
    IsUnramifiedOutside K (UniqueFactorizationMonoid.radical N) :=
  fun p hp dvd ↦ (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp hN).2 (h p hp dvd)

theorem isUnramifiedOutside_iff : IsUnramifiedOutside K N ↔
    ∀ v : HeightOneSpectrum (𝓞 K), ¬v.residueChar ∣ N → v.asIdeal.ramificationIdx ℤ = 1 := by
  constructor
  · refine fun h v ↦ not_imp_comm.1 fun ramified ↦ h _ v.residueChar_prime ?_
    exact (dvd_discr_iff_exists_ramificationIdx_ne_one K v.residueChar_prime).2 ⟨v, rfl, ramified⟩
  · intro h p hp dvd
    obtain ⟨v, rfl, ramified⟩ := (dvd_discr_iff_exists_ramificationIdx_ne_one K hp).1 dvd
    exact not_imp_comm.1 (h v) ramified

theorem differentExponent_le_ramificationIdx_int_mul (v : HeightOneSpectrum (𝓞 K)) :
    v.differentExponent ℚ ≤
      v.asIdeal.ramificationIdx ℤ * (1 + Nat.log v.residueChar (finrank ℚ K)) := by
  have hensel := v.differentExponent_lt_add_ord_lcmUpto (K := ℚ)
  rw [v.ramificationIdx_ringOfIntegers_rat, v.ord_natCast,
    Nat.factorization_lcmUpto _ v.residueChar_prime] at hensel
  linarith

theorem IsUnramifiedOutside.logRootDiscr_le (h : IsUnramifiedOutside K N) (hN : N ≠ 0) :
    logRootDiscr K ≤ log N + 6 * finrank ℚ K := by
  have unramified (v : HeightOneSpectrum (𝓞 K)) (not_dvd : ¬v.residueChar ∣ N) :
      v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    v.ramificationIdx_ringOfIntegers_rat.trans (isUnramifiedOutside_iff.1 h v not_dvd)
  simpa using logRootDiscr_le_of_unramified_of_not_dvd Set.finite_empty hN fun v _ ↦ unramified v

theorem IsUnramifiedOutside.natAbs_discr_le (h : IsUnramifiedOutside K N) (hN : N ≠ 0) :
    (discr K).natAbs ≤ (N * 3 ^ (6 * finrank ℚ K)) ^ finrank ℚ K := by
  have log_le : log |(discr K : ℝ)| ≤ log ((N * 3 ^ (6 * finrank ℚ K)) ^ finrank ℚ K) := by
    grw [← finrank_mul_logRootDiscr, h.logRootDiscr_le hN, ← exp_one_lt_three]
    simp [log_mul, hN]
  rw [← Nat.cast_le (α := ℝ)]
  simpa using (log_le_log_iff (by simp [discr_ne_zero]) (by positivity)).1 log_le

end NumberField
