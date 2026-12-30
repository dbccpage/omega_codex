import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TruncatedDeterminant.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem truncDet_sylvester_holds : TruncatedDetSylvester := by
  intro k E E' _ _ _ _ _ _ _ M c Xm Ym
  unfold truncatedDeterminant
  set b := Module.finBasis k E
  set b' := Module.finBasis k E'
  by_cases hc : c ∈ Finset.Icc 1 M
  · have h1 : ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) •
        (LinearMap.toMatrix b b (if i = c then Ym ∘ₗ Xm else 0)).map C =
        ((X ^ c : k[X]) • (LinearMap.toMatrix b' b Ym).map C) * (LinearMap.toMatrix b b' Xm).map C := by
      rw [Finset.sum_eq_single c]
      · simp only [if_true, LinearMap.toMatrix_comp b b' b, Matrix.map_mul, Matrix.smul_mul]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd hc h
    have h2 : ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) •
        (LinearMap.toMatrix b' b' (if i = c then Xm ∘ₗ Ym else 0)).map C =
        (LinearMap.toMatrix b b' Xm).map C * ((X ^ c : k[X]) • (LinearMap.toMatrix b' b Ym).map C) := by
      rw [Finset.sum_eq_single c]
      · simp only [if_true, LinearMap.toMatrix_comp b' b b', Matrix.map_mul, Matrix.mul_smul]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd hc h
    rw [h1, h2, Matrix.det_one_add_mul_comm]
  · have h1 : ∀ (F₀ : Type) [AddCommGroup F₀] [Module k F₀] [FiniteDimensional k F₀]
        (Z : F₀ →ₗ[k] F₀),
        ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) •
          (LinearMap.toMatrix (Module.finBasis k F₀) (Module.finBasis k F₀)
            (if i = c then Z else 0)).map C = 0 := by
      intro F₀ _ _ _ Z
      refine Finset.sum_eq_zero fun i hi => ?_
      have : i ≠ c := fun h => hc (h ▸ hi)
      simp [this]
    rw [h1 E (Ym ∘ₗ Xm), h1 E' (Xm ∘ₗ Ym)]
    simp

end G
end PadicSections
