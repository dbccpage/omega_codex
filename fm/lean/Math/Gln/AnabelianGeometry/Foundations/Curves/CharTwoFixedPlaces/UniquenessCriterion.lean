import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.MaximalIdeal
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Fractions
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ValuationSubringLocalization

noncomputable section

namespace PadicSections
namespace G

open Polynomial IsLocalRing

theorem place_unique_of_smooth_affine_point (k : Type) [Field k] (Y : Type) [Field Y] [Algebra k Y] (z y : Y)
    (hz : Transcendental k z)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y))
    (a b : k) (V W : B.HPlace k Y)
    (hV : V.1.valuation (z - algebraMap k Y a) < 1 ∧ V.1.valuation (y - algebraMap k Y b) < 1)
    (hW : W.1.valuation (z - algebraMap k Y a) < 1 ∧ W.1.valuation (y - algebraMap k Y b) < 1)
    (tu : AffineCoordinateSubring (k := k) z y) (ht : tu ∉ AffinePointIdeal z y a b) (g : k[X])
    (hrelB : (BivariateAeval (k := k) z y).rangeRestrict (X - C (C b)) * tu =
      (BivariateAeval (k := k) z y).rangeRestrict (C (X - C a)) *
        (BivariateAeval (k := k) z y).rangeRestrict (C g)) :
    V = W := by
  obtain ⟨kV1, kV2, -⟩ := HhpFixUniqA_key z y a b V hV.1 hV.2
  obtain ⟨kW1, kW2, -⟩ := HhpFixUniqA_key z y a b W hW.1 hW.2
  set M := AffinePointIdeal z y a b with hM
  have huM : (BivariateAeval (k := k) z y).rangeRestrict (C (X - C a)) ∈ M := Ideal.subset_span (Set.mem_insert _ _)
  have h1M : (1 : (AffineCoordinateSubring (k := k) z y)) ∉ M := fun h => by have := kV2 _ h; simp at this
  have hMmax : M.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨h1M, ?_⟩
    intro J x hMJ hx hxJ
    obtain ⟨c, hc⟩ := affineCoordinateSubring_exists_const_mod_point_ideal z y a b x
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hx
      simpa using hc
    have hcJ : (BivariateAeval (k := k) z y).rangeRestrict (C (C c)) ∈ J := by
      have := J.sub_mem hxJ (hMJ hc)
      simpa using this
    have e : (1 : (AffineCoordinateSubring (k := k) z y)) = (BivariateAeval (k := k) z y).rangeRestrict (C (C c⁻¹)) * (BivariateAeval (k := k) z y).rangeRestrict (C (C c)) := by
      rw [← map_mul, ← C_mul, ← C_mul, inv_mul_cancel₀ hc0, C_1, C_1, map_one]
    rw [e]
    exact J.mul_mem_left _ hcJ
  have : M.IsPrime := hMmax.isPrime
  have : IsNoetherianRing (AffineCoordinateSubring (k := k) z y) :=
    isNoetherianRing_of_surjective _ _ (BivariateAeval (k := k) z y).rangeRestrict (BivariateAeval (k := k) z y).rangeRestrict_surjective
  have : IsNoetherianRing (Localization.AtPrime M) :=
    IsLocalization.isNoetherianRing M.primeCompl _ inferInstance
  have : IsDomain (Localization.AtPrime M) :=
    IsLocalization.isDomain_localization M.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M)) :=
    IsLocalization.injective _ M.primeCompl_le_nonZeroDivisors
  have hu0 : (BivariateAeval (k := k) z y).rangeRestrict (C (X - C a)) ≠ 0 := by
    intro h0
    have := congrArg (fun t : (AffineCoordinateSubring (k := k) z y) => (t : Y)) h0
    simp only [coe_rangeRestrict_fst_sub_const] at this
    have e : z = algebraMap k Y a := by
      rw [← sub_eq_zero]; exact this
    exact hz (e ▸ isAlgebraic_algebraMap a)
  have hmax : maximalIdeal (Localization.AtPrime M) =
      Ideal.span {algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict (C (X - C a)))} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.2 ?_
      intro x hx
      rw [SetLike.mem_coe, Ideal.mem_comap]
      rcases hx with hx | hx
      · rw [hx]; exact Ideal.subset_span rfl
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        have hunit : IsUnit (algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) tu) :=
          IsLocalization.map_units (Localization.AtPrime M) (⟨_, ht⟩ : M.primeCompl)
        obtain ⟨v, hv⟩ := hunit
        have hr := congrArg (algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M)) hrelB
        rw [map_mul, map_mul, ← hv] at hr
        have e : algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict (X - C (C b))) =
            algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict (C (X - C a))) *
              (algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict (C g)) * ↑v⁻¹) := by
          calc algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict (X - C (C b)))
              = algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict (X - C (C b))) * ↑v * ↑v⁻¹ := by simp
            _ = _ := by rw [hr]; ring
        rw [e]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ huM
  have hnf : ¬ IsField (Localization.AtPrime M) := by
    rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    intro h0
    exact hu0 (hinj (by rw [h0, map_zero]))
  have hpr : (maximalIdeal (Localization.AtPrime M)).IsPrincipal := ⟨⟨_, hmax⟩⟩
  have : ValuationRing (Localization.AtPrime M) :=
    ((IsDiscreteValuationRing.TFAE (Localization.AtPrime M) hnf).out 5 2).1 hpr
  have hunitY : ∀ s : M.primeCompl, IsUnit ((AffineCoordinateSubring (k := k) z y).subtype (s : (AffineCoordinateSubring (k := k) z y))) := by
    intro s
    rw [isUnit_iff_ne_zero]
    intro h0
    apply s.2
    have : (s : (AffineCoordinateSubring (k := k) z y)) = 0 := Subtype.ext h0
    rw [this]
    exact M.zero_mem
  let φ : Localization.AtPrime M →+* Y := IsLocalization.lift hunitY
  have hφ : ∀ x : (AffineCoordinateSubring (k := k) z y), φ (algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) x) = x :=
    fun x => IsLocalization.lift_eq hunitY x
  have hloc : ∀ x : Y, (∃ b s : (AffineCoordinateSubring (k := k) z y), s ∉ M ∧ x * s = b) ∨ (∃ b s : (AffineCoordinateSubring (k := k) z y), s ∉ M ∧ x⁻¹ * s = b) := by
    intro x
    obtain ⟨α, β, hβ, hx⟩ := exists_eq_bivariateAeval_div z y hgen x
    by_cases hα : BivariateAeval z y α = 0
    · left
      exact ⟨0, 1, h1M, by rw [hx, hα]; simp⟩
    obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict α))
      (algebraMap (AffineCoordinateSubring (k := k) z y) (Localization.AtPrime M) ((BivariateAeval (k := k) z y).rangeRestrict β))
    obtain ⟨⟨n, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl c
    have hcs : φ (IsLocalization.mk' (Localization.AtPrime M) n s) * ((s : (AffineCoordinateSubring (k := k) z y)) : Y) = n := by
      have := congrArg φ (IsLocalization.mk'_spec (Localization.AtPrime M) n s)
      rw [map_mul, hφ, hφ] at this
      exact this
    rcases hc with hc | hc
    · right
      refine ⟨n, s, s.2, ?_⟩
      have h2 := congrArg φ hc
      rw [map_mul, hφ, hφ, RingHom.coe_rangeRestrict, RingHom.coe_rangeRestrict] at h2
      have e : x⁻¹ = φ (IsLocalization.mk' (Localization.AtPrime M) n s) := by
        rw [hx, inv_div, ← h2, mul_div_cancel_left₀ _ hα]
      rw [e, hcs]
    · left
      refine ⟨n, s, s.2, ?_⟩
      have h2 := congrArg φ hc
      rw [map_mul, hφ, hφ, RingHom.coe_rangeRestrict, RingHom.coe_rangeRestrict] at h2
      have e : x = φ (IsLocalization.mk' (Localization.AtPrime M) n s) := by
        rw [hx, ← h2, mul_div_cancel_left₀ _ hβ]
      rw [e, hcs]
  exact Subtype.ext (PadicSections.B.valuationSubring_eq_of_dominates V.1 W.1 (AffineCoordinateSubring (k := k) z y) M hMmax hloc kV1 kV2 kW1 kW2)

end G
end PadicSections
