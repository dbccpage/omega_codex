import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.PrimitivePolynomials

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable (X : FrobeniusLevelData)

theorem exists_eq_red_div_red (hX : X.IsFrobeniusLevelData) (z : X.K) :
    ∃ (a : X.A) (P : Polynomial X.Wk), X.NzP P ∧ z = X.red a / X.red (X.EvalAtCoordinate P) := by
  have hfd := finiteDimensional_of_isFrobeniusLevelData X hX
  have h1 : Algebra.IsAlgebraic X.K0 X.K := Algebra.IsAlgebraic.of_finite _ _
  have h2 : IsAlgebraic X.K0 z := Algebra.IsAlgebraic.isAlgebraic z
  have h3 : IsAlgebraic (Algebra.adjoin X.k {X.red X.Dt.y}) z :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin X.k {X.red X.Dt.y}) X.K0 X.K).mpr h2
  obtain ⟨w, hw0, hw⟩ := h3.exists_integral_multiple
  have hmem : w • z ∈ Set.range X.red := by
    rw [range_reduction_of_isFrobeniusLevelData X hX]
    exact ⟨w • z, hw, 0, by simp⟩
  obtain ⟨a, ha⟩ := hmem
  obtain ⟨w, hwm⟩ := w
  obtain ⟨P, rfl⟩ : ∃ P : Polynomial X.k, aeval (X.red X.Dt.y) P = w := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hwm
    exact hwm
  obtain ⟨P', hP'⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective P
  have hne : aeval (X.red X.Dt.y) P ≠ 0 := by
    intro h
    apply hw0
    exact Subtype.ext h
  have hP'n : X.NzP P' := by
    rw [NzP, ExpandPowerDivisibility.exists_isUnit_coeff_iff_map_residue_ne_zero, hP']
    intro h
    apply hne
    rw [h, map_zero]
  refine ⟨a, P', hP'n, ?_⟩
  rw [red_Dy_eq_aeval_map_residue X hX, hP', eq_div_iff hne, ha]
  rw [Subalgebra.smul_def]
  ring

end FrobeniusLevelData
end Hzk
end G
end PadicSections
