import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

theorem frattiniLayerField_le_succ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
    (S : Set (HPlace K F)) : FrattiniLayerField K F E l j S ≤ FrattiniLayerField K F E l (j + 1) S := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro σ hσ
  exact hx σ (FrattiniSeriesMap.frattiniSeries_succ_le l j hσ)

theorem setOf_mem_frattiniLayerField_eq_map (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
    (S : Set (HPlace K F)) :
    {y : E | ∃ h : y ∈ twT K F E l S, (⟨y, h⟩ : twT K F E l S) ∈ FrattiniLayerField K F E l j S} =
      ((FrattiniLayerField K F E l j S).map (twT K F E l S).val : Set E) := by
  ext y
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨⟨y, h⟩, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩

theorem exists_algebraMap_eq_of_pow_eq_one₄ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    [IsAlgClosed K] {l : ℕ} (hl : 0 < l) {z : E} (hz : z ^ l = 1) :
    ∃ c : K, algebraMap F E (algebraMap K F c) = z := by
  let _ : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  have hint : IsIntegral K z := by
    refine ⟨Polynomial.X ^ l - 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C 1 (Nat.pos_iff_ne_zero.mp hl)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hz]
  have hdeg : (minpoly K z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K z hdeg
  exact ⟨c, hc⟩

end UltralimitFunctionField
end G
end PadicSections
