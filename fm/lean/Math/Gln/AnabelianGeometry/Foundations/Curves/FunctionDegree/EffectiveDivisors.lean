import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open PadicSections.B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem zpow_le_zpow_of_lt_one_of_ge {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} (h : n ≤ m) : a ^ m ≤ a ^ n := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  subst hk
  rw [zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' h1.le k)

theorem zpow_le_zpow_iff_ge_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} : a ^ m ≤ a ^ n ↔ n ≤ m := by
  refine ⟨fun h => ?_, zpow_le_zpow_of_lt_one_of_ge h0 h1⟩
  by_contra hlt
  push Not at hlt
  have h2 : a ^ n ≤ a ^ (m + 1) := zpow_le_zpow_of_lt_one_of_ge h0 h1 (by omega)
  rw [zpow_add₀ h0, zpow_one] at h2
  have h3 : (a ^ m)⁻¹ * a ^ m ≤ (a ^ m)⁻¹ * (a ^ m * a) := by gcongr; exact h.trans h2
  rw [inv_mul_cancel₀ (zpow_ne_zero m h0), ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero m h0),
    one_mul] at h3
  exact absurd h1 (not_lt.2 h3)

theorem valuation_uniformizer_lt_one₃ {V : HPlace K F} {t : F} (ht : IsUnif V t) : V.1.valuation t < 1 := ht.1

theorem inRiemannRoch_mono_divisor {Y Z : HDiv K F} (hYZ : ∀ V, Y V ≤ Z V) {h : F} (hh : InL Y h) :
    InL Z h := fun V t ht =>
  (hh V t ht).trans (zpow_le_zpow_of_lt_one_of_ge (Voc_unif_ne_zero V ht) ht.1 (by linarith [hYZ V]))

theorem riemannRochSpace_mono_divisor {Y Z : HDiv K F} (hYZ : ∀ V, Y V ≤ Z V) : LSp Y ≤ LSp Z := fun _ hh =>
  (V.CPMove_mem _ _).2 (inRiemannRoch_mono_divisor hYZ ((V.CPMove_mem _ _).1 hh))

theorem poleDiv_apply_eq_max_zero_neg (E : HDiv K F) (V : HPlace K F) : poleDiv E V = max 0 (-E V) := by
  simp [poleDiv, Finsupp.mapRange_apply]

theorem poleDiv_nonneg (E : HDiv K F) (V : HPlace K F) : 0 ≤ poleDiv E V := by
  rw [poleDiv_apply_eq_max_zero_neg]; exact le_max_left _ _

theorem inL_poles {f : F} {D : HDiv K F} (h : PolesAre f D) : InL D f := by
  obtain ⟨E, hE, rfl⟩ := h
  intro V t ht
  rw [hE V t ht, zpow_le_zpow_iff_ge_of_lt_one (Voc_unif_ne_zero V ht) ht.1, poleDiv_apply_eq_max_zero_neg]
  have := le_max_right 0 (-E V)
  linarith

theorem deg_nonneg_of_effective₄ {D : HDiv K F} (hD : ∀ V, 0 ≤ D V) : 0 ≤ D.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => mul_nonneg (hD V) (Int.natCast_nonneg _)

theorem divisor_deg_mono₂ {Y Z : HDiv K F} (hYZ : ∀ V, Y V ≤ Z V) : Y.deg ≤ Z.deg := by
  have h := deg_nonneg_of_effective₄ (D := Z - Y) (fun V => by simp [hYZ V])
  rw [V.CPMove_deg_sub] at h
  linarith

theorem divisor_deg_zsmul₇ (n : ℤ) (D : HDiv K F) : (n • D).deg = n * D.deg := by
  have h : degHom K F (n • D) = n • degHom K F D := map_zsmul (degHom K F) n D
  rw [smul_eq_mul] at h
  exact h

end UltralimitFunctionField
end G
end PadicSections
