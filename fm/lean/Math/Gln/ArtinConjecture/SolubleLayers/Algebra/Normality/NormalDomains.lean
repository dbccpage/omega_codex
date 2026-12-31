import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
namespace ArtinSoluble.CA
open IsLocalRing
variable {R : Type} [CommRing R]

theorem isDomain_of_reduction {D : Type} [CommRing D] [IsDomain D] (π : R →+* D) (u : R)
    (hk : ∀ a, π a = 0 ↔ u ∣ a) (hu : u ∈ nonZeroDivisors R) [IsHausdorff (Ideal.span {u}) R] : IsDomain R := by
  have := π.domain_nontrivial
  have key : ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (t : R), a = u ^ n * t ∧ π t ≠ 0 := fun a ha => by
    by_contra! H
    refine ha (IsHausdorff.haus' (I := Ideal.span {u}) a fun n => ?_)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    induction n with
    | zero => simp
    | succ n ih => obtain ⟨t, e⟩ := ih; rw [e, pow_succ]; exact mul_dvd_mul_left _ ((hk _).1 (H n t e))
  have : NoZeroDivisors R := ⟨fun {a b} h => by
    by_contra! H
    obtain ⟨n, s, rfl, hs⟩ := key a H.1
    obtain ⟨m, t, rfl, ht⟩ := key b H.2
    exact mul_ne_zero hs ht (by rw [← map_mul, (pow_mem hu (n + m)).1 (s * t) (by linear_combination h), map_zero])⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsNoetherianRing R] [IsDomain R]

theorem isIntegral_div_iff {a : R} (ha : a ≠ 0) (b : R) :
    IsIntegral R (algebraMap R (FractionRing R) b / algebraMap R _ a) ↔ ∃ c ≠ 0, ∀ n : ℕ, a ^ n ∣ c * b ^ n := by
  rw [← isAlmostIntegral_iff_isIntegral]
  refine exists_congr fun c => and_congr mem_nonZeroDivisors_iff_ne_zero (forall_congr' fun n => exists_congr fun y => ?_)
  rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (by simp [ha]), ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    (IsFractionRing.injective R _).eq_iff, mul_comm y, eq_comm]

theorem dvd_of_pow_dvd [IsIntegrallyClosed R] {a b c : R} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : ∀ n : ℕ, a ^ n ∣ c * b ^ n) : a ∣ b := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_div_iff ha b).2 ⟨c, hc, h⟩)
  rw [eq_div_iff (by simp [ha]), ← map_mul] at hy
  exact Dvd.intro_left y (IsFractionRing.injective R _ hy)

theorem isIntegrallyClosed_of_reduction {D : Type} [CommRing D] [IsDomain D] [IsIntegrallyClosed D] (π : R →+* D)
    (hπ : Function.Surjective π) (u : R) (hk : ∀ a, π a = 0 ↔ u ∣ a) (hj : Ideal.span {u} ≤ Ideal.jacobson ⊥) :
    IsIntegrallyClosed R := by
  have := isNoetherianRing_of_surjective _ _ π hπ
  by_cases h0 : u = 0
  · exact .of_equiv (RingEquiv.ofBijective π ⟨(injective_iff_map_eq_zero _).2 (by simp [hk, h0]), hπ⟩).symm
  have hu : Prime u := ⟨h0, by simp [isUnit_iff_dvd_one, ← hk], by simp [← hk]⟩
  have can : ∀ {a : R}, ¬ u ∣ a → ∀ (n k : ℕ) (x : R), a ^ n ∣ u ^ k * x → a ^ n ∣ x := by
    rintro a ha n k x ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := hu.pow_dvd_of_dvd_mul_left k (mt hu.dvd_of_dvd_pow ha) ⟨x, hy.symm⟩
    exact ⟨z, mul_left_cancel₀ (pow_ne_zero k h0) (by linear_combination hy)⟩
  refine (isIntegrallyClosed_iff (FractionRing R)).2 fun {z} hz => ?_
  obtain ⟨b, a, ha0, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  replace ha0 := nonZeroDivisors.ne_zero ha0
  suffices a ∣ b by obtain ⟨y, rfl⟩ := this; exact ⟨y, by simp [ha0]⟩
  obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor ha0 hu.irreducible
  replace ha0 := right_ne_zero_of_mul ha0
  induction k generalizing b with
  | succ k ih =>
    obtain ⟨b, rfl⟩ : u ∣ b := by
      by_contra hb
      obtain ⟨c, hc, h⟩ := (isIntegral_div_iff (mul_ne_zero (pow_ne_zero _ h0) ha0) b).1 hz
      obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left hu hc
      exact hn (hu.pow_dvd_of_dvd_mul_right _ (mt hu.dvd_of_dvd_pow hb)
        ((pow_dvd_pow_of_dvd ⟨u ^ k * a, by ring⟩ _).trans (h _)))
    rw [pow_succ', mul_assoc] at hz ⊢
    rw [map_mul _ u, map_mul _ u, mul_div_mul_left _ _ (by simp [h0])] at hz
    exact mul_dvd_mul_left _ (ih _ hz)
  | zero =>
    rw [pow_zero, one_mul] at hz ⊢
    let N : Ideal R := (integralClosure R (FractionRing R)).toSubmodule.comap
      (LinearMap.toSpanSingleton R _ (algebraMap R _ a)⁻¹)
    have hN : ∀ b, b ∈ N ↔ ∃ c ≠ 0, ∀ n : ℕ, a ^ n ∣ c * b ^ n := fun b => by
      rw [← isIntegral_div_iff ha0, div_eq_mul_inv, ← Algebra.smul_def]; rfl
    suffices N ≤ Ideal.span {a} from Ideal.mem_span_singleton.1 (this ((hN b).2 ((isIntegral_div_iff ha0 b).1 hz)))
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) hj fun b hb => ?_
    obtain ⟨c, hc, h⟩ := (hN b).1 hb
    obtain ⟨k, c, hcu, rfl⟩ := WfDvdMonoid.max_power_factor hc hu.irreducible
    obtain ⟨r, hr⟩ : π a ∣ π b := dvd_of_pow_dvd ((hk a).not.2 ha) ((hk c).not.2 hcu) fun n => by
      simpa using map_dvd π (can ha n k (c * b ^ n) (by rw [← mul_assoc]; exact h n))
    obtain ⟨r, rfl⟩ := hπ r
    obtain ⟨b', e⟩ := (hk (b - a * r)).1 (by simp [hr])
    obtain ⟨c', hc', h'⟩ := (hN _).1 (sub_mem hb (N.mul_mem_right r ((hN a).2 ⟨1, by simp⟩)))
    exact Submodule.mem_sup.2 ⟨a * r, Ideal.mem_span_singleton.2 ⟨r, rfl⟩, u * b',
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self u) ((hN _).2 ⟨c', hc', fun n =>
        can ha n n _ (by rw [mul_left_comm, ← mul_pow, ← e]; exact h' n)⟩), by linear_combination -e⟩

end

instance isIntegrallyClosed_mvPowerSeries [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    (σ : Type) [Finite σ] : IsIntegrallyClosed (MvPowerSeries σ R) := by
  refine Finite.induction_empty_option (P := fun σ => IsIntegrallyClosed (MvPowerSeries σ R)) ?_ ?_ ?_ σ
  · exact fun e _ => .of_equiv (MvPowerSeries.renameEquiv R e).toRingEquiv
  · exact .of_equiv (MvPowerSeries.isEmptyEquiv PEmpty R).toRingEquiv.symm
  · intro σ _ _
    have : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
    have := isIntegrallyClosed_of_reduction (PowerSeries.constantCoeff (R := MvPowerSeries σ R))
      PowerSeries.constantCoeff_surj PowerSeries.X (fun _ => PowerSeries.X_dvd_iff.symm) (IsAdicComplete.le_jacobson_bot _)
    exact .of_equiv (MvPowerSeries.optionEquivLeft σ R).toRingEquiv.symm

instance isDomain_mvPowerSeries [IsDomain R] (σ : Type) : IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

variable [IsNoetherianRing R]

theorem isDomain_of_quotient [IsLocalRing R] {u : R} (hu : u ∈ nonZeroDivisors R)
    [IsDomain (R ⧸ Ideal.span {u})] : IsDomain R := 
  have := IsHausdorff.of_isLocalRing (Ideal.span {u}) R (Ideal.Quotient.nontrivial_iff.1 inferInstance)
  isDomain_of_reduction (Ideal.Quotient.mk (Ideal.span {u})) u (Ideal.Quotient.eq_zero_iff_dvd u) hu

variable [IsDomain R]

theorem isIntegrallyClosed_of_quotient [IsLocalRing R] (u : R) [IsDomain (R ⧸ Ideal.span {u})]
    [IsIntegrallyClosed (R ⧸ Ideal.span {u})] : IsIntegrallyClosed R := 
  isIntegrallyClosed_of_reduction (Ideal.Quotient.mk (Ideal.span {u})) Ideal.Quotient.mk_surjective u
    (Ideal.Quotient.eq_zero_iff_dvd u)
    ((le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 inferInstance)).trans (maximalIdeal_le_jacobson _))

variable [IsIntegrallyClosed R]

theorem isDiscreteValuationRing_of_height_one (P : Ideal R) [P.IsPrime] (h : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  have hd := IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
  rw [h] at hd
  have : IsIntegrallyClosed (Localization.AtPrime P) :=
    isIntegrallyClosed_of_isLocalization _ P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 1 (Localization.AtPrime P) := Ring.krullDimLE_iff.2 hd.le
  have : Ring.DimensionLEOne (Localization.AtPrime P) :=
    ⟨fun h1 h2 => Ring.krullDimLE_one_iff_of_noZeroDivisors.1 this _ h1 h2⟩
  have : IsDedekindDomain (Localization.AtPrime P) := {}
  exact ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) fun hf => by
    simp [ringKrullDim_eq_zero_of_isField hf] at hd).out 1 3).2 this

theorem height_of_isAssociatedPrime {a : R} (ha : a ≠ 0) {P : Ideal R}
    (h : IsAssociatedPrime P (R ⧸ Ideal.span {a})) : P.height = 1 := by
  obtain ⟨hP, b, hb⟩ := isAssociatedPrime_iff.1 h
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hm : ∀ x, x ∈ P ↔ a ∣ x * b := fun x => by
    rw [hb, ← Ideal.Quotient.eq_zero_iff_dvd]; simp [Algebra.smul_def]
  have haP : a ∈ P := (hm a).2 (dvd_mul_right _ _)
  obtain ⟨t, s, e, hs⟩ : ∃ t s, t * b = a * s ∧ s ∉ P := by
    by_contra! H
    have : ∀ n : ℕ, ∃ t ∈ P, a * b ^ n = a ^ n * t := fun n => by
      induction n with
      | zero => exact ⟨a, haP, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht, e⟩ := ih
        obtain ⟨s, hs⟩ := (hm t).1 ht
        exact ⟨s, H t s hs, by linear_combination b * e + a ^ n * hs⟩
    exact hP.one_notMem ((hm 1).2 ((dvd_of_pow_dvd ha ha fun n => (this n).imp fun _ h => h.2).mul_left _))
  refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t}) P
    ⟨⟨hP, by simpa using (hm t).2 ⟨s, e⟩⟩, fun Q hQ hle x hx => ?_⟩) ?_
  · obtain ⟨y, hy⟩ := (hm x).1 hx
    exact (hQ.1.mem_or_mem (hQ.2 (Ideal.mem_span_singleton.2 (⟨y, mul_left_cancel₀ ha (by
      linear_combination t * hy - x * e)⟩ : t ∣ s * x)))).resolve_left fun h => hs (hle h)
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact fun h => ha (h.le haP)

theorem dvd_of_height_one {a b : R} (ha : a ≠ 0)
    (h : ∀ P : Ideal R, P.IsPrime → P.height = 1 → a ∈ P → ∃ s ∉ P, a ∣ s * b) : a ∣ b := by
  by_contra hb
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ ((Ideal.Quotient.eq_zero_iff_dvd a b).not.2 hb)
  have hm : ∀ x, a ∣ x * b → x ∈ P := fun x hx => hle (by
    simpa [Algebra.smul_def] using (Ideal.Quotient.eq_zero_iff_dvd _ _).2 hx)
  obtain ⟨s, h1, h2⟩ := h P hP.isPrime (height_of_isAssociatedPrime ha hP) (hm _ (dvd_mul_right _ _))
  exact h1 (hm _ h2)

end ArtinSoluble.CA
