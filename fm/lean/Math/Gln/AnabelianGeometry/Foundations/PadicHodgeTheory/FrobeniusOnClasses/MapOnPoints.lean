import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.MapOnClasses
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section FrE
variable {r : ℕ} {O B K : Type} [NormedCommRing O] [NormedField B] [NormedCommRing K] {D : PolarGapData r O}
variable (φ : B →+* B) (q : ℕ) (C : PolarGapLaurentChart D B K) (hc : Continuous φ) (hn : ∀ c, ‖φ c‖ = ‖c‖ ^ q)
include hc hn

omit hc hn in
theorem coeff_of_single_single (j : Fin (r + 1)) (z : B) :
    C.co (C.of (Pi.single j (Pi.single (-1) z))) = Pi.single j (Pi.single (-1) z) := by
  refine coeff_of_eq_of_bounded_of_tendsto C _ ⟨‖z‖, fun j' i => ?_⟩ fun j' => ?_
  · by_cases hj : j' = j
    · subst hj; rw [Pi.single_eq_same]
      by_cases hi : i = -1
      · subst hi; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi, norm_zero]; exact norm_nonneg _
    · rw [Pi.single_eq_of_ne hj, Pi.zero_apply, norm_zero]; exact norm_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atBot.2 ⟨-2, fun i hi => ?_⟩
    by_cases hj : j' = j
    · subst hj; rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega)]
    · rw [Pi.single_eq_of_ne hj, Pi.zero_apply]

theorem coefficientwiseRingHom_pt (j : Fin (r + 1)) (y : B) :
    CoefficientwiseRingHom φ q C hc hn (C.pt j y) = C.pt j (φ y) := by
  unfold Lr.pt
  rw [map_sub, map_one]
  congr 1
  apply eq_of_coeff_eq₂ C
  show C.co (CoefficientwiseMap φ C _) = _
  rw [coeff_coefficientwiseMap₂ φ q C hc hn, coeff_of_single_single, coeff_of_single_single]
  funext j' i
  by_cases hj : j' = j
  · subst hj; simp only [Pi.single_eq_same]
    by_cases hi : i = -1
    · subst hi; simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne hi, map_zero]
  · simp only [Pi.single_eq_of_ne hj, Pi.zero_apply, map_zero]
end FrE
end PadicSections.G.LocalCurveModels
