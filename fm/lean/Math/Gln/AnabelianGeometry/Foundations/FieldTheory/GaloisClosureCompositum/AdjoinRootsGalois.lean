import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open IntermediateField Polynomial

theorem isGalois_adjoin_of_rootSet_subset {F L : Type} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (T : Set L) (hsep : ∀ z ∈ T, IsSeparable F z)
    (hcl : ∀ z ∈ T, (minpoly F z).rootSet L ⊆ T) : IsGalois F (adjoin F T) := by
  have e : adjoin F T = ⨆ z : T, adjoin F ((minpoly F z.1).rootSet L) := by
    rw [← adjoin_iUnion]
    congr 1
    ext w
    simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · intro hw
      refine ⟨w, hw, ?_⟩
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero (hsep w hw).isIntegral, minpoly.aeval F w⟩
    · rintro ⟨z, hz, hw⟩
      exact hcl z hz hw
  have hn : Normal F (adjoin F T) := by
    rw [e]
    haveI : ∀ z : T, Normal F (adjoin F ((minpoly F z.1).rootSet L)) := fun z =>
      Normal.of_isSplittingField (hFEp := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _))
    infer_instance
  haveI : Algebra.IsSeparable F (adjoin F T) := (isSeparable_adjoin_iff_isSeparable F L).2 hsep
  exact isGalois_iff.mpr ⟨inferInstance, hn⟩

end KummerReductionSourceData
end G
end PadicSections
