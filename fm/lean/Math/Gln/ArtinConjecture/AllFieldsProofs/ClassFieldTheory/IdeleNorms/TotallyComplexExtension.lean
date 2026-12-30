import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.TotallyComplexExtensionStatement
set_option autoImplicit false
open NumberField

namespace ArtinAllFieldsLemmas.TotallyComplexTower

theorem totCx_up (E : Type) [Field E] [NumberField E] (hE : IsTotallyComplex E)
    (K : Type) [Field K] [NumberField K] [Algebra E K] : IsTotallyComplex K := by
  refine ⟨fun w => ?_⟩
  by_contra h
  rw [InfinitePlace.not_isComplex_iff_isReal] at h
  have h2 := InfinitePlace.IsReal.comap (algebraMap E K) h
  exact InfinitePlace.not_isReal_iff_isComplex.mpr (hE.isComplex _) h2

end ArtinAllFieldsLemmas.TotallyComplexTower

theorem ArtinAllFieldsProofs.Z.B.totallyComplexExtension_holds : ArtinAllFieldsProofs.Z.B.TotallyComplexExtension := by
  unfold ArtinAllFieldsProofs.Z.B.TotallyComplexExtension
  intro E _ _ hE K _ _ _
  exact ArtinAllFieldsLemmas.TotallyComplexTower.totCx_up E hE K
