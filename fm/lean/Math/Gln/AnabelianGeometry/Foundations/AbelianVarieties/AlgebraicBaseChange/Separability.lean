import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.TranscendenceDegree

noncomputable section

open Classical

namespace PadicSections.G.BaseChangeSeparable

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂ PadicSections.G.BaseChangeAdjoin PadicSections.G.BaseChangeTranscendenceDegree

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem sep_up (F : IntermediateField K Ω) (E : IntermediateField k Ω) (h : F ≤ E.restrictScalars K)
    (a : Ω) (ha : IsSeparable F a) : IsSeparable E a := by
  letI : Algebra F E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  exact IsSeparable.tower_top E ha

theorem sep_adj (E : IntermediateField k Ω) (S : Set Ω) (h : ∀ a ∈ S, IsSeparable E a) :
    ∀ a ∈ IntermediateField.adjoin k S, IsSeparable E a := by
  have : IntermediateField.adjoin k S ≤ (separableClosure E Ω).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    exact (mem_separableClosure_iff).2 (h a ha)
  intro a ha
  exact (mem_separableClosure_iff).1 (this ha)

end PadicSections.G.BaseChangeSeparable
