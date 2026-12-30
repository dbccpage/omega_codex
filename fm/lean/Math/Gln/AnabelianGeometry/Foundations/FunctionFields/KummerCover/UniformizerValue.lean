import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.NewtonMethod
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.PlaceTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.IndependentConstantsMembership
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace H

open Polynomial PadicSections.B

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']

theorem extensionPlace_valuation_const_eq_one (P' : HPlace k F') {c : k} (hc : c ≠ 0) :
    P'.1.valuation (algebraMap k F' c) = 1 := by
  refine valuation_eq_one_of_mem_of_inv_mem₂₃ ((_root_.map_ne_zero _).2 hc) (P'.2.1 c) ?_
  rw [← map_inv₀]
  exact P'.2.1 _

theorem exists_base_valuation_eq_uniformizer (P' : HPlace k F') (hdeg : P'.deg = 1)
    (hdiv' : ∀ x : F', x ≠ 0 → ∃ D : HDiv k F', IsDivOf k F' x D)
    {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0) {u : F} {z : F'}
    (hz : z ^ n = algebraMap F F' u) (hu : P'.1.valuation (algebraMap F F' u) = 1)
    (hgen : ∀ x : F', ∃ q : F[X], x = aeval z q) {t' : F'} (ht' : IsUnif P' t') :
    ∃ α : F, P'.1.valuation (algebraMap F F' α) = P'.1.valuation t' := by
  set B := P'.1 with hBdef
  set ι := algebraMap F F' with hι
  have hnB : B.valuation (n : F') = 1 := by
    rw [← map_natCast (algebraMap k F') n]; exact extensionPlace_valuation_const_eq_one P' hnk
  have hzv : B.valuation z = 1 := by
    have h : B.valuation z ^ n = 1 := by rw [← map_pow, hz, hu]
    rcases lt_trichotomy (B.valuation z) 1 with h1 | h1 | h1
    · exact absurd h (ne_of_lt (pow_lt_one' h1 hn.ne'))
    · exact h1
    · exact absurd h (ne_of_gt (one_lt_pow' h1 hn.ne'))
  have hzB : z ∈ B := (B.valuation_le_one_iff z).1 hzv.le
  obtain ⟨d, hd⟩ := PadicSections.V.exists_const_valuation_sub_lt_one₄ P' hdeg hzB
  set C0 := algebraMap k F' d with hC0
  have hC0v : B.valuation C0 = 1 := by
    rw [Valuation.map_eq_of_sub_lt B.valuation (x := z) (y := C0)
      (by rw [Valuation.map_sub_swap, hzv]; exact hd), hzv]
  have hC0S : C0 ∈ ι.fieldRange :=
    ⟨algebraMap k F d, (IsScalarTower.algebraMap_apply k F F' d).symm⟩
  have hUS : ι u ∈ ι.fieldRange := ⟨u, rfl⟩
  have hε : B.valuation (C0 ^ n - ι u) < 1 := by
    rw [← hz, valuation_pow_sub_pow_eq B hn hnB hC0v (by rw [Valuation.map_sub_swap]; exact hd),
      Valuation.map_sub_swap]
    exact hd
  have hεt := ht'.2 _ hε
  have hN := newton_approximate_nthRoot B ι.fieldRange hn hnB hUS hC0S hC0v hε
  have ht'0 : t' ≠ 0 := uniformizer_ne_zero₇ ht'
  have ht'pos : 0 < B.valuation t' := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht'0)
  obtain ⟨q, hq⟩ := hgen t'
  have hq0 : q ≠ 0 := by rintro rfl; rw [map_zero] at hq; exact ht'0 hq
  obtain ⟨i0, -, hmax⟩ := (Finset.range (q.natDegree + 1)).exists_max_image
    (fun i => B.valuation (ι (q.coeff i))) ⟨0, by simp⟩
  set a := q.coeff i0 with ha
  have hmax' : ∀ i, B.valuation (ι (q.coeff i)) ≤ B.valuation (ι a) := by
    intro i
    by_cases hi : i ≤ q.natDegree
    · exact hmax i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero]; exact zero_le
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := hmax' q.natDegree
    rw [h0, map_zero, map_zero, le_zero_iff, Valuation.zero_iff, _root_.map_eq_zero] at h1
    exact hq0 (leadingCoeff_eq_zero.1 h1)
  have hιa0 : ι a ≠ 0 := (_root_.map_ne_zero _).2 ha0
  set R : F'[X] := (C a⁻¹ * q).map ι with hR
  have hRc : ∀ i, R.coeff i ∈ B := by
    intro i
    rw [hR, coeff_map, coeff_C_mul, map_mul, map_inv₀, mul_comm, ← div_eq_mul_inv,
      ← valuation_le_iff_div_mem₆ B hιa0]
    exact hmax' i
  have hRz : R.eval z = ι a⁻¹ * t' := by
    rw [hR, eval_map_algebraMap, map_mul, aeval_C, hq]
  obtain ⟨D, hD⟩ := hdiv' (ι a⁻¹) ((_root_.map_ne_zero _).2 (inv_ne_zero ha0))
  have hβv := hD P' t' ht'
  set N := (D P').toNat + 1 with hNdef
  obtain ⟨C, ⟨c, rfl⟩, hC1, hC2⟩ := hN N
  have hcv : B.valuation (ι c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt B.valuation (x := C0) (y := ι c) (by rw [hC0v]; exact hC1),
      hC0v]
  have hcB : ι c ∈ B := (B.valuation_le_one_iff _).1 hcv.le
  have hzc1 : B.valuation (z - ι c) < 1 := by
    have : z - ι c = (z - C0) - (ι c - C0) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hd hC1)
  have hzc : B.valuation (z - ι c) ≤ B.valuation t' ^ (N + 1) := by
    rw [← valuation_pow_sub_pow_eq B hn hnB hzv hzc1, hz, Valuation.map_sub_swap]
    exact hC2.trans (pow_le_pow_left' hεt _)
  have happ := valuation_eval_sub_eval_le B R hRc hzB hcB
  rw [hRz, hR, eval_map_algebraMap, aeval_algebraMap_apply] at happ
  set b := aeval c (C a⁻¹ * q) with hb
  have hlt : B.valuation t' ^ (N + 1) < B.valuation (ι a⁻¹ * t') := by
    rw [map_mul, hβv, ← zpow_add_one₀ ht'pos.ne', ← zpow_natCast]
    apply zpow_lt_zpow_right_of_lt_one₀ ht'pos ht'.1
    have := Int.self_le_toNat (D P')
    rw [hNdef]; push_cast; omega
  have hbv : B.valuation (ι b) = B.valuation (ι a⁻¹ * t') :=
    Valuation.map_eq_of_sub_lt B.valuation
      (by rw [Valuation.map_sub_swap]; exact lt_of_le_of_lt (happ.trans hzc) hlt)
  refine ⟨b * a, ?_⟩
  have e1 : ι a⁻¹ * ι a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  rw [map_mul, map_mul, hbv, ← map_mul, mul_comm (ι a⁻¹) t', mul_assoc, e1, mul_one]

end H
end PadicSections
