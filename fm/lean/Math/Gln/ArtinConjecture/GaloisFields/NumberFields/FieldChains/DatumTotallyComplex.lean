import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.Defs
set_option autoImplicit false

open NumberField

namespace ArtinGaloisProofs.TotallyComplexOfLe

theorem isTotallyComplex_of_le₁₁ {E K : DworkFamily.St.Fld} [IsTotallyComplex E] (h : E ≤ K) : IsTotallyComplex K := by
  letI : Algebra E K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  refine ⟨fun w => ?_⟩
  rcases w.isReal_or_isComplex with hr | hc
  · exact absurd (hr.comap (algebraMap E K))
      (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · exact hc

end ArtinGaloisProofs.TotallyComplexOfLe

theorem ArtinGalois.ZCoh.datumTotallyComplex_holds : ArtinGalois.ZCoh.DatumTotallyComplex := by
  unfold ArtinGalois.ZCoh.DatumTotallyComplex
  intro B D
  exact ArtinGaloisProofs.TotallyComplexOfLe.isTotallyComplex_of_le₁₁ D.hEK
