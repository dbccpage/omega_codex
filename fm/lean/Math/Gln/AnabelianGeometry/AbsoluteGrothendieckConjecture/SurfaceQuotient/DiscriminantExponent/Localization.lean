import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.DeterminantBoundValuationRing
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section

section
variable {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] (π : S) [hP : (Ideal.span {π}).IsPrime]

abbrev localizationAtPrimeElement : Type := Localization.AtPrime (Ideal.span {π})

instance instIsDomainLocalizationAtPrimeElement : IsDomain (localizationAtPrimeElement π) := IsLocalization.isDomain_of_local_atPrime hP

theorem not_dvd_iff_mem_primeCompl_span (a : S) : ¬ π ∣ a ↔ a ∈ (Ideal.span {π}).primeCompl := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]

theorem isUnit_algebraMap_localization_of_not_dvd (a : S) (h : ¬ π ∣ a) : IsUnit (algebraMap S (localizationAtPrimeElement π) a) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff (localizationAtPrimeElement π) (Ideal.span {π}) a).mpr ((not_dvd_iff_mem_primeCompl_span π a).mp h)

theorem algebraMap_primeLocalization_injective : Function.Injective (algebraMap S (localizationAtPrimeElement π)) :=
  IsLocalization.injective (localizationAtPrimeElement π) (Ideal.span {π}).primeCompl_le_nonZeroDivisors

theorem exists_eq_prime_pow_mul_not_dvd (hπ : Prime π) (a : S) (ha : a ≠ 0) :
    ∃ (k : ℕ) (a' : S), a = π ^ k * a' ∧ ¬ π ∣ a' := by
  haveI : WfDvdMonoid S := IsNoetherianRing.wfDvdMonoid
  have hf : ∃ n, ¬ π ^ (n + 1) ∣ a := FiniteMultiplicity.of_prime_left hπ ha
  classical
  have hk : ¬ π ^ (Nat.find hf + 1) ∣ a := Nat.find_spec hf
  have hk' : π ^ Nat.find hf ∣ a := by
    rcases Nat.eq_zero_or_pos (Nat.find hf) with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have := Nat.find_min hf (show Nat.find hf - 1 < Nat.find hf by omega)
      rw [not_not, Nat.sub_add_cancel hpos] at this; exact this
  obtain ⟨a', ha'⟩ := hk'
  refine ⟨Nat.find hf, a', ha', fun h => hk ?_⟩
  have h2 : π ^ (Nat.find hf + 1) ∣ π ^ Nat.find hf * a' := by rw [pow_succ]; exact mul_dvd_mul_left _ h
  rwa [← ha'] at h2

theorem prime_algebraMap_primeLocalization (hπ : Prime π) : Prime (algebraMap S (localizationAtPrimeElement π) π) := by
  have h0 : algebraMap S (localizationAtPrimeElement π) π ≠ 0 := fun h => hπ.ne_zero (algebraMap_primeLocalization_injective π (by rw [h, map_zero]))
  rw [← Ideal.span_singleton_prime h0, ← Set.image_singleton, ← Ideal.map_span,
    Localization.AtPrime.map_eq_maximalIdeal]
  infer_instance

theorem isDiscreteValuationRing_primeLocalization (hπ : Prime π) : IsDiscreteValuationRing (localizationAtPrimeElement π) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap S (localizationAtPrimeElement π) π, (prime_algebraMap_primeLocalization π hπ).irreducible, ?_⟩
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {π}).primeCompl x
  have ha : a ≠ 0 := by rintro rfl; exact hx (IsLocalization.mk'_zero _)
  obtain ⟨k, a', rfl, ha'⟩ := exists_eq_prime_pow_mul_not_dvd π hπ a ha
  have hu : IsUnit (IsLocalization.mk' (localizationAtPrimeElement π) a' s) :=
    (IsLocalization.AtPrime.isUnit_mk'_iff (localizationAtPrimeElement π) (Ideal.span {π}) a' s).mpr ((not_dvd_iff_mem_primeCompl_span π a').mp ha')
  refine ⟨k, hu.unit, ?_⟩
  rw [IsUnit.unit_spec, ← map_pow, IsLocalization.mul_mk'_eq_mk'_of_mul]

theorem le_of_pow_dvd_algebraMap_pow_mul (hπ : Prime π) (N v : ℕ) (u : S) (hu : ¬ π ∣ u)
    (h : algebraMap S (localizationAtPrimeElement π) π ^ N ∣ algebraMap S (localizationAtPrimeElement π) (π ^ v * u)) : N ≤ v := by
  have hp := prime_algebraMap_primeLocalization π hπ
  rw [map_mul, map_pow] at h
  have h' : algebraMap S (localizationAtPrimeElement π) π ^ N ∣ algebraMap S (localizationAtPrimeElement π) π ^ v :=
    (IsUnit.dvd_mul_right (isUnit_algebraMap_localization_of_not_dvd π u hu)).mp h
  exact (pow_dvd_pow_iff hp.ne_zero hp.not_unit).mp h'

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
