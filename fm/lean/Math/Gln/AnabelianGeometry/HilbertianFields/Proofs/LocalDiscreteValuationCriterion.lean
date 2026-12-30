import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.AssociatedPrimeLocalization
open IsLocalRing

theorem isDiscreteValuationRing_of_maximalIdeal_mul_dvd {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S] [IsLocalRing S] {x b : S}
    (x0 : x ≠ 0) (xm : x ∈ maximalIdeal S) (h : ∀ a ∈ maximalIdeal S, x ∣ a * b) (n : ¬ x ∣ b) :
    IsDiscreteValuationRing S := by
  have nf : ¬ IsField S := fun f => x0 (Ideal.mem_bot.1 (isField_iff_maximalIdeal_eq.1 f ▸ xm))
  have b0 : b ≠ 0 := fun z => n (z ▸ dvd_zero x)
  refine ((IsDiscreteValuationRing.TFAE S nf).out 1 5).2 (show (maximalIdeal S).IsPrincipal from ?_)
  by_cases u : ∃ a ∈ maximalIdeal S, ∃ c, IsUnit c ∧ a * b = x * c
  · obtain ⟨a, am, c, hc, e⟩ := u
    obtain ⟨d, hd⟩ := hc.exists_right_inv
    refine ⟨a, le_antisymm (fun a' m => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 am)⟩
    obtain ⟨c', e'⟩ := h a' m
    refine Ideal.mem_span_singleton'.2 ⟨c' * d, mul_right_cancel₀ b0 ?_⟩
    linear_combination c' * d * e + c' * x * hd - e'
  · let K := FractionRing S
    have i := IsFractionRing.injective S K
    have xK : algebraMap S K x ≠ 0 := (map_ne_zero_iff _ i).2 x0
    have : IsIntegral S (algebraMap S K b / algebraMap S K x) :=
      isIntegral_of_smul_mem_submodule (Submodule.map (Algebra.linearMap S K) (maximalIdeal S))
        ((Submodule.ne_bot_iff _).2 ⟨_, ⟨x, xm, rfl⟩, xK⟩) ((IsNoetherian.noetherian _).map _) _ (by
          rintro _ ⟨a, am, rfl⟩
          obtain ⟨c, e⟩ := h a am
          refine ⟨c, (mem_maximalIdeal c).2 fun hc => u ⟨a, am, c, hc, e⟩, ?_⟩
          rw [Algebra.linearMap_apply, Algebra.linearMap_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, mul_comm b,
            e, map_mul, mul_div_cancel_left₀ _ xK])
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact absurd ⟨y, i (by rw [map_mul, hy, mul_div_cancel₀ _ xK])⟩ n

theorem isDiscreteValuationRing_localization_associatedPrime {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] {x b : R} (Q : Ideal R)
    [Q.IsPrime] (x0 : x ≠ 0) (h : ∀ a, a ∈ Q ↔ x ∣ a * b) : IsDiscreteValuationRing (Localization.AtPrime Q) := by
  let S := Localization.AtPrime Q
  have i : Function.Injective (algebraMap R S) := IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing Q.primeCompl S inferInstance
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  refine isDiscreteValuationRing_of_maximalIdeal_mul_dvd (x := algebraMap R S x) (b := algebraMap R S b) ((map_ne_zero_iff _ i).2 x0)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff S Q x).2 ((h x).2 (dvd_mul_right x b))) (fun a m => ?_) ?_
  · obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj Q.primeCompl a
    have rQ : r ∈ Q := (IsLocalization.AtPrime.to_map_mem_maximal_iff S Q r).1 (e ▸ Ideal.mul_mem_right _ _ m)
    have d := map_dvd (algebraMap R S) ((h r).1 rQ)
    rw [map_mul, ← show a * algebraMap R S s = algebraMap R S r from e, mul_right_comm] at d
    exact (IsLocalization.map_units S s).dvd_mul_right.1 d
  · rintro ⟨a, ha⟩
    obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj Q.primeCompl a
    refine s.2 ((h s).2 ⟨r, i ?_⟩)
    rw [map_mul, map_mul, ha, ← show a * algebraMap R S s = algebraMap R S r from e]
    ring

end HilbertianFields.HilbertianProofs.AssociatedPrimeLocalization
