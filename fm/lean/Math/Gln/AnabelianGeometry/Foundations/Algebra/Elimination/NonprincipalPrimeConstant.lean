import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem e1FreeA_key {R : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    [UniqueFactorizationMonoid R[X]] (P : Ideal R[X]) (hP : P.IsPrime)
    (hnp : ¬ Submodule.IsPrincipal P) : ∃ c : R, c ≠ 0 ∧ C c ∈ P := by
  have hne : P ≠ ⊥ := by
    rintro rfl
    exact hnp ⟨⟨0, by simp⟩⟩
  obtain ⟨h, hhP, hh⟩ := hP.exists_mem_prime_of_ne_bot hne
  by_cases hd : h.natDegree = 0
  · refine ⟨h.coeff 0, ?_, ?_⟩
    · intro h0
      apply hh.ne_zero
      rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]
    · rwa [← eq_C_of_natDegree_eq_zero hd]
  have hprim := hh.irreducible.isPrimitive hd
  obtain ⟨g, hgP, hg⟩ : ∃ g ∈ P, ¬ h ∣ g := by
    by_contra hc
    push Not at hc
    apply hnp
    refine ⟨⟨h, le_antisymm ?_ ?_⟩⟩
    · intro g hg
      exact Ideal.mem_span_singleton.2 (hc g hg)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hhP
  let K := FractionRing R
  have hirr : Irreducible (h.map (algebraMap R K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hh.irreducible
  have hndvd : ¬ h.map (algebraMap R K) ∣ g.map (algebraMap R K) := fun hd' =>
    hg ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).2 hd')
  obtain ⟨u, v, huv⟩ := (hirr.coprime_iff_not_dvd).2 hndvd
  obtain ⟨b1, hb1, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b2, hb2, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  refine ⟨b1 * b2, mul_ne_zero (nonZeroDivisors.ne_zero hb1) (nonZeroDivisors.ne_zero hb2), ?_⟩
  have key : C b2 * IsLocalization.integerNormalization (nonZeroDivisors R) u * h +
      C b1 * IsLocalization.integerNormalization (nonZeroDivisors R) v * g = C (b1 * b2) := by
    apply map_injective (algebraMap R K) (IsFractionRing.injective R K)
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hU, hV, Algebra.smul_def,
      Polynomial.algebraMap_apply, map_mul]
    linear_combination (C (algebraMap R K b1) * C (algebraMap R K b2)) * huv
  rw [← key]
  exact P.add_mem (P.mul_mem_left _ hhP) (P.mul_mem_left _ hgP)

end G
end PadicSections
