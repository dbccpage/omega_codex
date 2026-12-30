import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.UniqueZero

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial IntermediateField

theorem adjoin_adjoinSimple_gen_eq_top₃ {k M : Type} [Field k] [Field M] [Algebra k M] (x : M) :
    IntermediateField.adjoin k {AdjoinSimple.gen k x} = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin k {x}).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

theorem adjoin_inv_eq_top {k L : Type} [Field k] [Field L] [Algebra k L] (y : L)
    (h : IntermediateField.adjoin k {y} = ⊤) : IntermediateField.adjoin k {y⁻¹} = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have : y⁻¹⁻¹ ∈ IntermediateField.adjoin k {y⁻¹} :=
    inv_mem (IntermediateField.subset_adjoin k _ rfl)
  rwa [inv_inv] at this

theorem finiteZerosAndPoles_of_finite_above (hAb : FiniteValuationsAbove) : FiniteZerosAndPoles := by
  intro k M _ _ _ hk hF x hx
  have := hk
  by_cases halg : IsAlgebraic k x
  · obtain ⟨c, rfl⟩ := hF.2.2 x halg
    have hc : c ≠ 0 := by rintro rfl; simp at hx
    convert Set.finite_empty
    ext v
    simp [valuation_algebraMap_eq_one_of_finite v c hc]
  · have hfd := finiteDimensional_adjoin_of_transcendental₃ hF x halg
    set g : IntermediateField.adjoin k {x} := AdjoinSimple.gen k x with hg
    have htrg : Transcendental k g := fun h => halg (by
      have := h.algHom (IntermediateField.adjoin k {x}).val
      simpa [hg] using this)
    have htrg' : Transcendental k g⁻¹ := fun h => htrg (IsAlgebraic.inv_iff.1 h)
    have hgen := adjoin_adjoinSimple_gen_eq_top₃ (k := k) x
    have hgen' := adjoin_inv_eq_top g hgen
    have hA := (subsingleton_zeros_of_generator g htrg hgen).finite
    have hB := (subsingleton_zeros_of_generator g⁻¹ htrg' hgen').finite
    refine ((hA.union hB).biUnion fun u _ => hAb _ M hfd u).subset ?_
    rintro v ⟨hv, hvx⟩
    have hu1 : (v.comap (algebraMap (IntermediateField.adjoin k {x}) M)).valuation g ≠ 1 := by
      rw [Ne, valuation_comap_eq_one_iff₄]
      exact hvx
    refine Set.mem_biUnion (x := v.comap (algebraMap (IntermediateField.adjoin k {x}) M)) ?_ rfl
    set u := v.comap (algebraMap (IntermediateField.adjoin k {x}) M)
    by_cases hle : u.valuation g ≤ 1
    · exact Or.inl ⟨(u.valuation_le_one_iff _).1 hle, lt_of_le_of_ne hle hu1⟩
    · push Not at hle
      have hlt : u.valuation g⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hle
      exact Or.inr ⟨(u.valuation_le_one_iff _).1 hlt.le, hlt⟩

end KummerReductionSourceData
end G
end PadicSections
