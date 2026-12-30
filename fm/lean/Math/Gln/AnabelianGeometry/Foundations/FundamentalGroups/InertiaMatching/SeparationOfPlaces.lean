import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

theorem placesSeparatedByLayer_alg (l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] : Algebra.IsAlgebraic L (maximalProLExtension k L A l) := by
  show Algebra.IsAlgebraic L (twT k L A l Set.univ)
  unfold twT
  exact IntermediateField.isAlgebraic_iSup fun i => by
    have := i.2.1
    infer_instance

theorem placesSeparatedByLayer_layer (l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (a : maximalProLExtension k L A l) :
    ∃ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) ∧ a ∈ fixedLayer H := by
  have := placesSeparatedByLayer_alg l k L A
  have hi : IsIntegral L a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have : FiniteDimensional L (IntermediateField.adjoin L {a}) :=
    IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin L {a}).fixingSubgroup,
    IntermediateField.fixingSubgroup_isOpen _, ?_⟩
  have hle : IntermediateField.adjoin L {a} ≤
      IntermediateField.fixedField (IntermediateField.adjoin L {a}).fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).2 le_rfl
  exact hle (IntermediateField.mem_adjoin_simple_self L a)

theorem placesSeparatedByLayer_holds : PlacesSeparatedByLayer := by
  intro l k L A _ _ _ _ _ W W' hne
  by_contra h
  push Not at h
  apply hne
  apply Subtype.ext
  ext a
  obtain ⟨H, hH, ha⟩ := placesSeparatedByLayer_layer l k L A a
  exact SetLike.ext_iff.1 (h H hH) ⟨a, ha⟩

end G
end PadicSections

end
