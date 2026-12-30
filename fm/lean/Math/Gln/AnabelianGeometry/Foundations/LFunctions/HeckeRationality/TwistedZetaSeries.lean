import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.LowCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.DegreeCharacters
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.Residues

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem effectiveDivisorCount_of_neg {j : ℤ} (hj : j < 0) : effectiveDivisorCount ka K j = 0 := by
  unfold effectiveDivisorCount
  have : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j} = ∅ := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h hd
    have := divisor_deg_nonneg_of_nonneg₃ h
    omega
  rw [this, Set.ncard_empty]

theorem isIdeleDivisor_uniformizerIdele (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (E : B.HDiv ka K) : IsIdDiv (piE pi E) E := by
  intro V t ht
  rw [piE_apply₃, Units.val_zpow_eq_zpow_val, map_zpow₀, valuation_eq_of_isUnif₁₇ (hpi V) ht]

theorem cf_one_eq_zpow_mul_effectiveDivisorCount {F : Type} [Field F] (pi : B.HPlace ka K → Kˣ) (χ : Ide ka K →* Fˣ) (z : F)
    (hχ : ∀ E : B.HDiv ka K, (χ (piE pi E) : F) = z ^ E.deg)
    (hfin : ∀ j : ℤ, {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j}.Finite) (j : ℤ) :
    cf pi (fun _ => (1 : F)) χ ∅ j = z ^ j * (effectiveDivisorCount ka K j : F) := by
  unfold cf effectiveDivisorCount
  have hS : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j ∧ ∀ v ∈ (∅ : Finset (B.HPlace ka K)), E v = 0} =
      {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j} := by
    ext E; simp
  change ∑ᶠ E ∈ {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j ∧ ∀ v ∈ (∅ : Finset (B.HPlace ka K)), E v = 0},
    (1 : F) * (χ (piE pi E) : F) = _
  rw [hS, finsum_mem_eq_finite_toFinset_sum _ (hfin j), Set.ncard_eq_toFinset_card _ (hfin j)]
  rw [Finset.sum_congr rfl (g := fun _ => z ^ j) fun E hE => by
    rw [Set.Finite.mem_toFinset] at hE
    rw [one_mul, hχ, hE.2]]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem twisted_zeta_series_mul_denominator_eq_mk {F : Type} [Field F] (N : ℤ → ℕ) (hN : ∀ j : ℤ, j < 0 → N j = 0) (q : ℕ)
    (a : ℕ → ℤ) (ha : ∀ n : ℕ, a n = (N n : ℤ) - ((q : ℤ) + 1) * N ((n : ℤ) - 1) + (q : ℤ) * N ((n : ℤ) - 2))
    (z : F) :
    PowerSeries.mk (fun n : ℕ => z ^ (n : ℤ) * (N n : F)) *
        ((1 - PowerSeries.C z * PowerSeries.X) * (1 - PowerSeries.C ((q : F) * z) * PowerSeries.X)) =
      PowerSeries.mk (fun n : ℕ => z ^ (n : ℤ) * (a n : F)) := by
  set s : ℕ → F := fun n : ℕ => z ^ (n : ℤ) * (N n : F) with hs
  have e : PowerSeries.mk s * ((1 - PowerSeries.C z * PowerSeries.X) *
      (1 - PowerSeries.C ((q : F) * z) * PowerSeries.X)) =
      PowerSeries.mk s - PowerSeries.C (z + q * z) * (PowerSeries.mk s * PowerSeries.X ^ 1) +
        PowerSeries.C ((q : F) * z * z) * (PowerSeries.mk s * PowerSeries.X ^ 2) := by
    simp only [map_add, map_mul]
    ring
  rw [e]
  ext n
  rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
  simp only [PowerSeries.coeff_mk]
  rw [ha n]
  have hm1 := hN (-1) (by norm_num)
  have hm2 := hN (-2) (by norm_num)
  rcases n with _ | _ | n
  · simp [hs, hm1, hm2]
  · simp [hs, hm1]
    ring
  · rw [if_pos (by omega : 1 ≤ n + 2), if_pos (by omega : 2 ≤ n + 2),
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    have h1 : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((n + 2 : ℕ) : ℤ) - 2 = ((n : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]
    simp only [hs, zpow_natCast]
    push_cast
    ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
