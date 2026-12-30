import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Additivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {k F}

theorem dlog_logDeriv (D : Derivation k F F) {t u : F} (ht : t ≠ 0) (hu : u ≠ 0) (n : ℤ) :
    D (t ^ n * u) / (t ^ n * u) = (n : F) * (D t / t) + D u / u := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow]
  simp only [smul_eq_mul, zsmul_eq_mul]
  have htn : t ^ n ≠ 0 := zpow_ne_zero n ht
  rw [zpow_sub_one₀ ht]
  field_simp
  ring

theorem dlog_resF_intCast_mul (V : Place k F) (n : ℤ) (f : F) :
    placeResidue V ((n : F) * f) = (n : k) * placeResidue V f := by
  rw [← resF_smul_eq V (n : k) f, Algebra.smul_def, map_intCast]

theorem resF_dlog_zpow_mul (V : Place k F) {t u : F} (ht : t ≠ 0) (hu : u ≠ 0) (n : ℤ) :
    placeResidue V (dx k F (t ^ n * u) / (t ^ n * u)) =
      (n : k) * placeResidue V (dx k F t / t) + placeResidue V (dx k F u / u) := by
  rw [dlog_logDeriv (dx k F) ht hu n, resF_add_eq, dlog_resF_intCast_mul]

theorem dlog_isRegularAt (V : Place k F) {t g : F} (ht : IsUnif V t) {c : k}
    (hc : V.1.valuation (g - algebraMap k F c) < 1) :
    IsRegularAt V ((g - algebraMap k F c) * dx k F t / t) := by
  have hdx := dx_ne_zero_of_uniformiser V ht
  refine ⟨t, ht, hdx, ?_⟩
  have e : (g - algebraMap k F c) * dx k F t / t / dx k F t = (g - algebraMap k F c) / t := by
    field_simp
  rw [e, ← V.1.valuation_le_one_iff, map_div₀]
  have ht0 : V.1.valuation t ≠ 0 := by simpa using ht.1
  rw [div_le_one₀ (zero_lt_iff.2 ht0)]
  exact ht.2.2 _ hc

theorem resF_mul_dlog_eq_mul_resF_dlog (V : Place k F)
    (hreg : ∀ f : F, IsRegularAt V f → placeResidue V f = 0) {t g : F} (ht : IsUnif V t) {c : k}
    (hc : V.1.valuation (g - algebraMap k F c) < 1) :
    placeResidue V (g * dx k F t / t) = c * placeResidue V (dx k F t / t) := by
  have e : g * dx k F t / t =
      c • (dx k F t / t) + (g - algebraMap k F c) * dx k F t / t := by
    rw [Algebra.smul_def]; ring
  rw [e, resF_add_eq, resF_smul_eq, hreg _ (dlog_isRegularAt V ht hc), add_zero]

theorem dlog_isRegularAt_unit (V : Place k F) {t u : F} (ht : IsUnif V t)
    (hu1 : V.1.valuation u = 1) (hD : dx k F u / dx k F t ∈ V.1) :
    IsRegularAt V (dx k F u / u) := by
  have hdx := dx_ne_zero_of_uniformiser V ht
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu1; exact zero_ne_one hu1
  refine ⟨t, ht, hdx, ?_⟩
  have hinv : u⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have e : dx k F u / u / dx k F t = dx k F u / dx k F t * u⁻¹ := by
    field_simp
  rw [e]
  exact mul_mem hD hinv

theorem resF_dlog_zpow_mul_eq_of_resF_dlog (V : Place k F) {t u : F} (ht : IsUnif V t) (hu0 : u ≠ 0)
    (hA : placeResidue V (dx k F t / t) = 1) (hB : placeResidue V (dx k F u / u) = 0) (n : ℤ) :
    placeResidue V (dx k F (t ^ n * u) / (t ^ n * u)) = n := by
  rw [resF_dlog_zpow_mul V ht.1 hu0, hA, hB, mul_one, add_zero]

theorem resF_mul_dlog_eq_of_resF_dlog_eq_one (V : Place k F)
    (hreg : ∀ f : F, IsRegularAt V f → placeResidue V f = 0) {t g : F} (ht : IsUnif V t) {c : k}
    (hc : V.1.valuation (g - algebraMap k F c) < 1) (hA : placeResidue V (dx k F t / t) = 1) :
    placeResidue V (g * dx k F t / t) = c := by
  rw [resF_mul_dlog_eq_mul_resF_dlog V hreg ht hc, hA, mul_one]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
