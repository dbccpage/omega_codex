import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.PlacesAndPrimes.MaximalIdeal
import Gln.AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.FixedFieldDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.Conjugacy

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open NumberField

theorem valuation_eq_one_of_notMem_pu (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (s : 𝓞 (Fx W)) (hs : s ∉ pu W u) : u.valuation (((s : Fx W) : HE.Cl ℚ)) = 1 := by
  rw [mem_pu_iff_valuation_lt_one] at hs
  exact le_antisymm (valuation_le_one_of_isIntegral_int u (isIntegral_coe_ringOfIntegers_Fx W s)) (not_lt.mp hs)

theorem mem_iff_exists_denominator_notMem_pu (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (hu : u ≠ ⊤) (y : Fx W) :
    ((y : HE.Cl ℚ) ∈ u) ↔ ∃ a s : 𝓞 (Fx W), s ∉ pu W u ∧ y * (s : Fx W) = (a : Fx W) := by
  constructor
  · intro hy
    have : (pu W u).IsPrime := pu_isPrime W u
    let R := Localization.AtPrime (pu W u)
    have : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 (Fx W)) (pu_ne_bot W u hu) R
    have hinj : Function.Injective (algebraMap (𝓞 (Fx W)) R) :=
      IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors (pu W u))
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 (Fx W)) y
    have hb0 : (b : Fx W) ≠ 0 := by
      intro h0; exact nonZeroDivisors.ne_zero hb (RingOfIntegers.coe_injective (by simpa using h0))
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap (𝓞 (Fx W)) R a) (algebraMap (𝓞 (Fx W)) R b)
    · obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (pu W u).primeCompl c
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hc
      have he : a * a₁ = b * s₁ := hinj hc
      have he' : y * (a₁ : Fx W) = ((s₁ : 𝓞 (Fx W)) : Fx W) := by
        rw [← hab]; field_simp
        exact_mod_cast he
      by_cases ha₁ : a₁ ∈ pu W u
      · exfalso
        have h1 := valuation_eq_one_of_notMem_pu W u s₁ s₁.2
        have h2 := (mem_pu_iff_valuation_lt_one W u a₁).mp ha₁
        have h3 : u.valuation (y : HE.Cl ℚ) ≤ 1 := (u.valuation_le_one_iff _).mpr hy
        have h4 : u.valuation ((y : HE.Cl ℚ) * ((a₁ : Fx W) : HE.Cl ℚ)) < 1 := by
          rw [Valuation.map_mul]
          calc u.valuation (y : HE.Cl ℚ) * u.valuation ((a₁ : Fx W) : HE.Cl ℚ)
              ≤ 1 * u.valuation ((a₁ : Fx W) : HE.Cl ℚ) := mul_le_mul_of_nonneg_right h3 zero_le
            _ < 1 := by rw [one_mul]; exact h2
        have he'' : (y : HE.Cl ℚ) * ((a₁ : Fx W) : HE.Cl ℚ) = (((s₁ : 𝓞 (Fx W)) : Fx W) : HE.Cl ℚ) := by
          rw [← he']; push_cast; rfl
        rw [he'', h1] at h4
        exact lt_irrefl _ h4
      · exact ⟨s₁, a₁, ha₁, he'⟩
    · obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (pu W u).primeCompl c
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hc
      have he : b * a₁ = a * s₁ := hinj hc
      refine ⟨a₁, s₁, s₁.2, ?_⟩
      rw [← hab]; field_simp
      exact_mod_cast he.symm
  · rintro ⟨a, s, hs, h⟩
    have h1 := valuation_eq_one_of_notMem_pu W u s hs
    have h2 : u.valuation ((a : Fx W) : HE.Cl ℚ) ≤ 1 := valuation_le_one_of_isIntegral_int u (isIntegral_coe_ringOfIntegers_Fx W a)
    have h3 : (y : HE.Cl ℚ) * ((s : Fx W) : HE.Cl ℚ) = ((a : Fx W) : HE.Cl ℚ) := by
      rw [← h]; push_cast; rfl
    have h4 := congrArg u.valuation h3
    rw [Valuation.map_mul, h1, mul_one] at h4
    rw [← u.valuation_le_one_iff, h4]; exact h2

theorem exists_act_eq_of_pu_eq (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (hW : IsOpen (W : Set (HE.GK ℚ)))
    (u₁ u₂ : ValuationSubring (HE.Cl ℚ)) (h₁ : u₁ ≠ ⊤) (h₂ : u₂ ≠ ⊤) (h : pu W u₁ = pu W u₂) :
    ∃ g ∈ W, HE.act g u₁ = u₂ := by
  have hc : u₁.comap (algebraMap (Fx W) (AlgebraicClosure ℚ)) = u₂.comap (algebraMap (Fx W) (AlgebraicClosure ℚ)) := by
    ext y
    show ((y : HE.Cl ℚ) ∈ u₁) ↔ ((y : HE.Cl ℚ) ∈ u₂)
    rw [mem_iff_exists_denominator_notMem_pu W u₁ h₁, mem_iff_exists_denominator_notMem_pu W u₂ h₂, h]
  obtain ⟨σ, hσ⟩ := ConjugatePlacesOfClosure.conj (Fx W) u₁ u₂ hc
  refine ⟨σ.symm.restrictScalars ℚ, ?_, ?_⟩
  · have hm : σ.symm.restrictScalars ℚ ∈ (Fx W).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact σ.symm.commutes ⟨x, hx⟩
    exact (SetLike.ext_iff.mp (fixingSubgroup_Fx_of_isOpen W hW) _).mp hm
  · ext x
    exact hσ x

end RealQuadraticModularity
end G
end PadicSections
