import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion
open PadicSections.B PadicSections.G.LocalCurveModels

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_algebraMap_eq_one₃ (V : HPlace K F) {c : K} (hc : c ≠ 0) : V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : algebraMap K F c ∈ V.1 := V.2.1 c
  have h2 : (algebraMap K F c)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
  have hne : algebraMap K F c ≠ 0 := by simpa using hc
  have a := (V.1.valuation_le_one_iff _).2 h1
  have b := (V.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hv : V.1.valuation (algebraMap K F c) ≠ 0 := by simpa using hne
  exact le_antisymm a (by
    by_contra hlt; push Not at hlt
    have : 1 < (V.1.valuation (algebraMap K F c))⁻¹ := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hv, hlt⟩
    exact absurd b (not_le.2 this))

theorem valuation_eq_one_of_isUnif_sub_const (V : HPlace K F) {a : F} {c : K} (hc : c ≠ 0) (ht : IsUnif V (a - algebraMap K F c)) :
    V.1.valuation a = 1 := by
  have hl : V.1.valuation (a - algebraMap K F c) < V.1.valuation (algebraMap K F c) := by
    rw [valuation_algebraMap_eq_one₃ V hc]; exact ht.1
  have h' : V.1.valuation ((a - algebraMap K F c) + algebraMap K F c) = 1 := by
    rw [Valuation.map_add_eq_of_lt_right _ hl]; exact valuation_algebraMap_eq_one₃ V hc
  simpa using h'

theorem mul_pow_mem_place_iff {V : HPlace K F} {t x : F} {E : HDiv K F} (ht : IsUnif V t) (hE : IsDivOf K F x E) (m : ℕ) :
    x * t ^ m ∈ V.1 ↔ 0 ≤ E V + m := by
  have h0 := valuation_ne_zero_of_isUnif₄ ht
  rw [← V.1.valuation_le_one_iff, map_mul, hE V t ht, map_pow, ← zpow_natCast, ← zpow_add₀ h0]
  have := valuation_zpow_le_zpow_iff_of_isUnif₂ ht (E V + m) 0
  rw [zpow_zero] at this
  exact this

theorem mem_place_iff_order_nonneg {V : HPlace K F} {t x : F} {E : HDiv K F} (ht : IsUnif V t) (hE : IsDivOf K F x E) :
    x ∈ V.1 ↔ 0 ≤ E V := by
  simpa using mul_pow_mem_place_iff ht hE 0

end PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion
