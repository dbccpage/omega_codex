import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.GaloisKatzComparison
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.UniversalCharacterTheorem
import Gln.ArtinConjecture.AllFields.RankOne.Main
namespace ArtinAllFields.Zeta.ZetaKatzMeasure
variable {p : ℕ} [Fact p.Prime] (B : ArtinSoluble.Z.Base p)

theorem rankOneKatzMeasure_of_isStd (h : B.IsStd) : ArtinAllFieldsProofs.C.RankOneKatzMeasure B := ArtinAllFields.RankOneForms.rankOneKatzMeasure_of_isStd₂ B h

theorem inputs (h : B.IsStd) : Inputs B :=
  have z := rankOneKatzMeasure_of_isStd B h
  ⟨ArtinAllFieldsProofs.C.universalCharacterTheorem_of_rankOneKatzMeasure B h z, fun star π S le av lev => (z.isKatz star π S _ av.rank le (B.isModulus star le lev.1 lev.2)).bound,
    fun star _ _ le av lev _ => ArtinAllFieldsLemmas.RankOneKatzPole₂.val₀_katz z star av.rank le av lev⟩

end ArtinAllFields.Zeta.ZetaKatzMeasure
