import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosAndSubfield

namespace PadicSections
namespace Y
open PadicSections.B Polynomial

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_zero_of_transcendental₂ {x : F} (hx : Transcendental K x) : ∃ Q : HPlace K F, Q.1.valuation x < 1 := by
  let p : Ideal K[X] := Ideal.span {X}
  have : p.IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  have hu : ∀ y : p.primeCompl, IsUnit ((aeval x : K[X] →ₐ[K] F).toRingHom (y : K[X])) := by
    intro y
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have hy0 : (y : K[X]) ≠ 0 := fun h0 => y.2 (h0 ▸ p.zero_mem)
    exact hx ⟨_, hy0, h⟩
  let f : Localization.AtPrime p →+* F :=
    IsLocalization.lift (M := p.primeCompl) (g := (aeval x : K[X] →ₐ[K] F).toRingHom) hu
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hf : ∀ q : K[X], f (algebraMap K[X] (Localization.AtPrime p) q) = aeval x q := fun q => by
    simp only [f, IsLocalization.lift_eq]; rfl
  have hXnu : ¬ IsUnit (algebraMap K[X] (Localization.AtPrime p) X) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p X]
    exact fun h => h (Ideal.subset_span rfl)
  have hnu : ¬ IsUnit (f.codRestrict B.toSubring hB (algebraMap K[X] (Localization.AtPrime p) X)) :=
    fun h => hXnu (isUnit_of_map_unit _ _ h)
  have hxB : x ∈ B := by rw [← aeval_X (R := K) x, ← hf]; exact hB _
  have hlt : B.valuation x < 1 := by
    rw [show x = ((⟨x, hxB⟩ : B) : F) from rfl, ← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    apply hnu
    have e : f.codRestrict B.toSubring hB (algebraMap K[X] (Localization.AtPrime p) X) = ⟨x, hxB⟩ :=
      Subtype.ext (by rw [RingHom.codRestrict_apply, hf, aeval_X])
    rw [e]; exact h
  refine ⟨⟨B, fun c => ?_, fun h => ?_⟩, hlt⟩
  · have : algebraMap K F c = f (algebraMap K[X] (Localization.AtPrime p) (C c)) := by
      rw [hf, aeval_C]
    rw [this]; exact hB _
  · have h1 : B.valuation x = 1 := by
      have hx0 : x ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hlt
        exact hx ⟨X, X_ne_zero, by rw [aeval_X, h0]⟩
      have hi : x⁻¹ ∈ B := by rw [h]; exact ValuationSubring.mem_top _
      have a1 := (B.valuation_le_one_iff x).2 hxB
      have a2 := (B.valuation_le_one_iff _).2 hi
      rw [map_inv₀] at a2
      exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))).1 a2)
    rw [h1] at hlt; exact lt_irrefl _ hlt

end
end Y
end PadicSections
