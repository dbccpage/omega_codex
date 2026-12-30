import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.FactorizationOfFunctions

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem valuation_eq_zpow_of_isUnitAtPoint {X0 Y0 : F} {a b : K} {t h : F} (V : PadicSections.B.HPlace K F)
    (hV : IsPlaceAtPoint X0 Y0 V a b) {n : ℤ} {u : F} (hu : IsUnitAtPoint X0 Y0 a b u) (e : h = t ^ n * u) :
    V.1.valuation h = V.1.valuation t ^ n := by
  rw [e, map_mul, map_zpow₀, hu V hV, mul_one]

theorem mem_place_iff_exponent_nonneg {X0 Y0 : F} {a b : K} {t h : F} (ht : t ≠ 0) (V : PadicSections.B.HPlace K F)
    (hV : IsPlaceAtPoint X0 Y0 V a b) (htv : V.1.valuation t < 1) {n : ℤ} {u : F}
    (hu : IsUnitAtPoint X0 Y0 a b u) (e : h = t ^ n * u) : h ∈ V.1 ↔ 0 ≤ n := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht)
  rw [← V.1.valuation_le_one_iff, valuation_eq_zpow_of_isUnitAtPoint V hV hu e]
  exact zpow_le_one_iff_right_of_lt_one₀ h0 htv

theorem isPlaceAtPoint_unique {X0 Y0 : F} {a b : K} {t : F} (ht : t ≠ 0)
    (hall : ∀ h : F, h ≠ 0 → FactorsAsPowMulUnitAtPoint X0 Y0 a b t h) (V V' : PadicSections.B.HPlace K F)
    (hV : IsPlaceAtPoint X0 Y0 V a b) (hV' : IsPlaceAtPoint X0 Y0 V' a b) (htv : V.1.valuation t < 1)
    (htv' : V'.1.valuation t < 1) : V = V' := by
  apply Subtype.ext
  ext h
  by_cases hh : h = 0
  · subst hh; exact ⟨fun _ => V'.1.zero_mem, fun _ => V.1.zero_mem⟩
  · obtain ⟨n, u, hu, e⟩ := hall h hh
    rw [mem_place_iff_exponent_nonneg ht V hV htv hu e, mem_place_iff_exponent_nonneg ht V' hV' htv' hu e]

theorem isUnif_of_factorsAsPowMulUnitAtPoint {X0 Y0 : F} {a b : K} {t : F} (ht : t ≠ 0)
    (hall : ∀ h : F, h ≠ 0 → FactorsAsPowMulUnitAtPoint X0 Y0 a b t h) (V : PadicSections.B.HPlace K F)
    (hV : IsPlaceAtPoint X0 Y0 V a b) (htv : V.1.valuation t < 1) : PadicSections.B.IsUnif V t := by
  refine ⟨htv, fun h hh1 => ?_⟩
  by_cases hh : h = 0
  · subst hh; rw [map_zero]; exact zero_le
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht)
  obtain ⟨n, u, hu, e⟩ := hall h hh
  rw [valuation_eq_zpow_of_isUnitAtPoint V hV hu e] at hh1 ⊢
  have hn : 1 ≤ n := by
    by_contra hc
    have h1 : V.1.valuation t ^ (0 : ℤ) ≤ V.1.valuation t ^ n :=
      (zpow_le_zpow_iff_right_of_lt_one₀ h0 htv).2 (by omega)
    rw [zpow_zero] at h1
    exact absurd hh1 (not_lt.2 h1)
  calc V.1.valuation t ^ n ≤ V.1.valuation t ^ (1 : ℤ) :=
        (zpow_le_zpow_iff_right_of_lt_one₀ h0 htv).2 hn
    _ = V.1.valuation t := zpow_one _
