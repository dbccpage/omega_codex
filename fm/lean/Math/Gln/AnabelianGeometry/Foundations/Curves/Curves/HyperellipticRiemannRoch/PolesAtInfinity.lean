import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPlacesAtInfinity

open RiemannRochSubspace₂

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

open Classical in
def ee (w : K) : ℕ := if w = 0 then 2 else 1

theorem x_ne_zero {f : K[X]} (C : KCurve K F f) : C.x ≠ 0 := by
  intro h
  have h1 : (X : K[X]) = 0 := (transcendental_iff.1 C.tr) X (by simp [h])
  exact X_ne_zero h1

theorem val_const_le (V : PadicSections.B.HPlace K F) (c : K) : V.1.valuation (algebraMap K F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem le_one_of_near (V : PadicSections.B.HPlace K F) {z : F} {c : K}
    (h : V.1.valuation (z - algebraMap K F c) < 1) : V.1.valuation z ≤ 1 := by
  have e : z = (z - algebraMap K F c) + algebraMap K F c := by ring
  rw [e]
  exact (V.1.valuation.map_add _ _).trans (max_le h.le (val_const_le V c))

theorem fin_int {f : K[X]} (C : KCurve K F f) (V : PadicSections.B.HPlace K F) {a b : K}
    (h : C.IsFirstChartPoint V a b) : V.1.valuation C.x ≤ 1 ∧ V.1.valuation C.y ≤ 1 :=
  ⟨le_one_of_near V h.1, le_one_of_near V h.2⟩

theorem inf_one_lt {f : K[X]} (C : KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {w : K}
    (h : C.IsSecondChartPoint g V 0 w) : 1 < V.1.valuation C.x := by
  have h1 : V.1.valuation C.x⁻¹ < 1 := by simpa using h.1
  have hx0 : V.1.valuation C.x ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact x_ne_zero C
  rw [map_inv₀] at h1
  exact (inv_lt_one₀ (zero_lt_iff.2 hx0)).1 h1

theorem inf_y {f : K[X]} (C : KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {w : K}
    (h : C.IsSecondChartPoint g V 0 w) : V.1.valuation C.y ≤ V.1.valuation C.x ^ (g + 1) := by
  have hu : V.1.valuation (C.y / C.x ^ (g + 1)) ≤ 1 := le_one_of_near V h.2
  have e : C.y = C.y / C.x ^ (g + 1) * C.x ^ (g + 1) :=
    (div_mul_cancel₀ _ (pow_ne_zero _ (x_ne_zero C))).symm
  calc V.1.valuation C.y = V.1.valuation (C.y / C.x ^ (g + 1) * C.x ^ (g + 1)) := by rw [← e]
    _ = V.1.valuation (C.y / C.x ^ (g + 1)) * V.1.valuation C.x ^ (g + 1) := by
        rw [map_mul, map_pow]
    _ ≤ V.1.valuation C.x ^ (g + 1) := mul_le_of_le_one_left' hu

theorem unif_exists (hPt : PlaceAtSomeChartPoint.{u}) (hUn : HyperellipticUniformizers.{u}) [IsAlgClosed K] {f : K[X]} {g : ℕ}
    (C : KCurve K F f) (hs : KSmooth f g) (V : PadicSections.B.HPlace K F) : ∃ t, PadicSections.B.IsUnif V t := by
  rcases hPt K F f g C hs V with ⟨a, b, h⟩ | ⟨w, h⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨C.y, (hUn K F f g C hs V).2.1 a h⟩
    · exact ⟨_, (hUn K F f g C hs V).1 a b h hb⟩
  · by_cases hw : w = 0
    · subst hw; exact ⟨_, (hUn K F f g C hs V).2.2.2 h⟩
    · exact ⟨_, (hUn K F f g C hs V).2.2.1 w h hw⟩


theorem inf_key {f : K[X]} (C : KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F)
    (h1 : V.1.valuation C.x⁻¹ < 1) (hnd : f.natDegree < 2 * g + 2) :
    V.1.valuation (C.y / C.x ^ (g + 1)) ^ 2 ≤ V.1.valuation C.x⁻¹ := by
  have hx0 := x_ne_zero C
  have e : (C.y / C.x ^ (g + 1)) ^ 2 = aeval C.x f * C.x⁻¹ ^ (2 * g + 2) := by
    rw [div_pow, C.eq, div_eq_mul_inv, ← pow_mul, inv_pow]
    ring_nf
  rw [← map_pow, e, aeval_eq_sum_range' hnd, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  have e2 : f.coeff i • C.x ^ i * C.x⁻¹ ^ (2 * g + 2) =
      algebraMap K F (f.coeff i) * C.x⁻¹ ^ (2 * g + 2 - i) := by
    have e3 : C.x⁻¹ ^ (2 * g + 2) = C.x⁻¹ ^ i * C.x⁻¹ ^ (2 * g + 2 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [e3, Algebra.smul_def, ← mul_assoc, mul_assoc (algebraMap K F _), ← mul_pow,
      mul_inv_cancel₀ hx0, one_pow, mul_one]
  rw [e2, map_mul, map_pow]
  calc V.1.valuation (algebraMap K F (f.coeff i)) * V.1.valuation C.x⁻¹ ^ (2 * g + 2 - i)
      ≤ 1 * V.1.valuation C.x⁻¹ :=
        mul_le_mul' (val_const_le V _) (pow_le_of_le_one zero_le h1.le (by omega))
    _ = V.1.valuation C.x⁻¹ := one_mul _

theorem inf_x (hOn : PlacePointOnCurve.{u}) (hUn : HyperellipticUniformizers.{u}) [IsAlgClosed K] {f : K[X]} {g : ℕ}
    (C : KCurve K F f) (hs : KSmooth f g) (V : PadicSections.B.HPlace K F) {w : K} (h : C.IsSecondChartPoint g V 0 w)
    {t : F} (ht : PadicSections.B.IsUnif V t) :
    V.1.valuation C.x ≤ V.1.valuation t ^ (-((ee w : ℕ) : ℤ)) := by
  have hx0 := x_ne_zero C
  have hvx0 : V.1.valuation C.x ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hx0
  by_cases hw : w = 0
  · subst hw
    have hu := (hUn K F f g C hs V).2.2.2 h
    have htv := unif_val_eq V ht hu
    have hc : f.coeff (2 * g + 2) = 0 := by
      have := (hOn K F f g C hs V).2 0 h
      rw [← this]; ring
    have hnd : f.natDegree < 2 * g + 2 := by
      rcases hs.2.2.2 with h' | h'
      · omega
      · exfalso
        have hl : f.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, h']; exact hc
        exact hs.2.2.1.ne_zero (Polynomial.leadingCoeff_eq_zero.1 hl)
    have h1 : V.1.valuation C.x⁻¹ < 1 := by simpa using h.1
    have hk := inf_key C g V h1 hnd
    have hu0 : 0 < V.1.valuation (C.y / C.x ^ (g + 1)) :=
      zero_lt_iff.2 (PadicSections.B.Voc_unif_ne_zero V hu)
    simp only [ee]
    rw [zpow_neg, zpow_natCast, htv]
    rw [map_inv₀] at hk
    calc V.1.valuation C.x = (V.1.valuation C.x)⁻¹⁻¹ := (inv_inv _).symm
      _ ≤ (V.1.valuation (C.y / C.x ^ (g + 1)) ^ 2)⁻¹ :=
        (inv_le_inv₀ (inv_pos.2 (zero_lt_iff.2 hvx0)) (pow_pos hu0 2)).2 hk
  · have hx := (hUn K F f g C hs V).2.2.1 w h hw
    have htv := unif_val_eq V ht hx
    simp only [ee, if_neg hw]
    rw [htv, map_inv₀]
    simp

end HyperellipticPlacesAtInfinity
end K
end PadicSections

end
