import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.DiscreteValues
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.AlgebraHom

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

theorem exists_valuation_eq_unif_pow₂ (hF : IsFunField K' F) (Q : HPlace K' F) {t : F} (ht : IsUnif Q t)
    {f : F} (hf : f ≠ 0) (hle : Q.1.valuation f ≤ 1) :
    ∃ m : ℕ, Q.1.valuation f = Q.1.valuation t ^ m := by
  have hγ : 0 < Q.1.valuation t :=
    zero_lt_iff.2 (by rw [ne_eq, map_eq_zero]; exact ne_zero_of_isUnif₁₆ Q ht)
  by_contra H
  push Not at H
  have hall : ∀ m : ℕ, Q.1.valuation f < Q.1.valuation t ^ m := by
    intro m
    induction m with
    | zero => exact lt_of_le_of_ne (by simpa using hle) (by simpa using H 0)
    | succ m ih =>
      have hp : 0 < Q.1.valuation t ^ m := pow_pos hγ m
      have h1 : Q.1.valuation (f / t ^ m) < 1 := by
        rw [map_div₀, map_pow]; exact (div_lt_one₀ hp).2 ih
      have h2 := ht.2 _ h1
      rw [map_div₀, map_pow, div_le_iff₀ hp] at h2
      refine lt_of_le_of_ne ?_ (H (m + 1))
      rw [pow_succ, mul_comm (Q.1.valuation t ^ m)]
      exact h2
  exact not_forall_valuation_lt_unif_pow hF Q ht hf hall

theorem exists_valuation_eq_unif_zpow₃ (hF : IsFunField K' F) (Q : HPlace K' F) {t : F} (ht : IsUnif Q t)
    {f : F} (hf : f ≠ 0) : ∃ n : ℤ, Q.1.valuation f = Q.1.valuation t ^ n := by
  by_cases hle : Q.1.valuation f ≤ 1
  · obtain ⟨m, hm⟩ := exists_valuation_eq_unif_pow₂ hF Q ht hf hle
    exact ⟨m, by rw [hm, zpow_natCast]⟩
  · push Not at hle
    have hi : Q.1.valuation f⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ hle).le
    obtain ⟨m, hm⟩ := exists_valuation_eq_unif_pow₂ hF Q ht (inv_ne_zero hf) hi
    refine ⟨-(m : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← hm, map_inv₀, inv_inv]

theorem exists_valuation_uniformizer_pow_mul_le_one (hF : IsFunField K' F) (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) :
    ∀ f : F, ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1 := by
  intro f
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  have hγ0 : Q.1.valuation t ≠ 0 := by rw [ne_eq, map_eq_zero]; exact ne_zero_of_isUnif₁₆ Q ht
  obtain ⟨n, hn⟩ := exists_valuation_eq_unif_zpow₃ hF Q ht hf
  refine ⟨(-n).toNat, ?_⟩
  rw [map_mul, map_pow, hn, ← zpow_natCast, ← zpow_add₀ hγ0]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((-n).toNat : ℤ) + n by omega)
  rw [hk, zpow_natCast]
  exact pow_le_one₀ zero_le ht.1.le

end Y

theorem placeExpansionExists_holds : PadicSections.Y.PlaceExpansionExists := by
  intro K' F _ _ _ hK hF Q t ht
  have ht0 := PadicSections.Y.ne_zero_of_isUnif₁₆ Q ht
  have hres := fun f (hf : Q.1.valuation f ≤ 1) => PadicSections.Y.exists_const_valuation_sub_lt_one₅ hF Q hf
  have hN := PadicSections.Y.exists_valuation_uniformizer_pow_mul_le_one hF Q ht
  have htl : Q.1.valuation t ≤ 1 := ht.1.le
  have hγ0 : Q.1.valuation t ≠ 0 := by rw [ne_eq, map_eq_zero]; exact ht0
  refine ⟨{ toFun := PadicSections.Y.LaurentExpansionAtPlace Q t
            map_one' := by
              have := PadicSections.Y.laurentExpansionAtPlace_algebraMap Q ht ht0 hres hN 1
              rw [map_one, map_one] at this; exact this
            map_mul' := PadicSections.Y.laurentExpansionAtPlace_mul Q ht ht0 hres hN
            map_zero' := by
              have := PadicSections.Y.laurentExpansionAtPlace_algebraMap Q ht ht0 hres hN 0
              rw [map_zero, map_zero] at this; exact this
            map_add' := PadicSections.Y.laurentExpansionAtPlace_add Q ht ht0 hres hN
            commutes' := fun c => by
              rw [PadicSections.Y.laurentExpansionAtPlace_algebraMap Q ht ht0 hres hN c]
              exact (LaurentSeries.algebraMap_apply K' c).symm }, ht, ?_, ?_⟩
  · show PadicSections.Y.LaurentExpansionAtPlace Q t t = V.LaurentSeriesX
    rw [PadicSections.Y.laurentExpansionAtPlace_of_valuation_le_one Q ht ht0 hres hN htl,
      PadicSections.Y.Lau_ser_eq Q ht ht0 hres (PadicSections.Y.Ps3_X Q htl),
      HahnSeries.ofPowerSeries_X]
    rfl
  · intro f
    show Q.1.valuation f ≤ 1 ↔ ∀ n : ℤ, n < 0 → (PadicSections.Y.LaurentExpansionAtPlace Q t f).coeff n = 0
    constructor
    · intro hf n hn
      rw [PadicSections.Y.laurentExpansionAtPlace_of_valuation_le_one Q ht ht0 hres hN hf, PowerSeries.coeff_coe, if_pos hn]
    · intro H
      by_contra hf
      push Not at hf
      have hf0 : f ≠ 0 := by rintro rfl; rw [map_zero] at hf; exact absurd hf (not_lt.2 zero_le)
      obtain ⟨n, hn⟩ := PadicSections.Y.exists_valuation_eq_unif_zpow₃ hF Q ht hf0
      have hneg : n < 0 := by
        by_contra hn0
        push Not at hn0
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn0
        rw [hn, hk, zpow_natCast] at hf
        exact absurd hf (not_lt.2 (pow_le_one₀ zero_le htl))
      have hm : (((-n).toNat : ℕ) : ℤ) = -n := by omega
      have hu : Q.1.valuation (t ^ (-n).toNat * f) = 1 := by
        rw [map_mul, map_pow, hn, ← zpow_natCast, ← zpow_add₀ hγ0, hm, neg_add_cancel, zpow_zero]
      have hc := H (-(((-n).toNat : ℕ) : ℤ)) (by omega)
      rw [PadicSections.Y.Lau_key Q ht ht0 hres hN hu.le] at hc
      have e := HahnSeries.coeff_single_mul_add (r := (1 : K')) (a := (0 : ℤ))
        (b := -(((-n).toNat : ℕ) : ℤ))
        (x := HahnSeries.ofPowerSeries ℤ K' (PadicSections.Y.PowerSeriesExpansionAtPlace Q t (t ^ (-n).toNat * f)))
      rw [zero_add] at e
      rw [e, one_mul, PowerSeries.coeff_coe, if_neg (lt_irrefl 0)] at hc
      have hlow := PadicSections.Y.Ps3_low Q ht (PadicSections.Y.seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres hu.le) hc
      rw [hu] at hlow
      exact lt_irrefl _ hlow

end PadicSections
