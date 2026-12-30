import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights

set_option autoImplicit false

theorem ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds : ArtinGalois.AutomorphyLiftingGlobalData.PotCrystallineHasWeilDeligne := by
  intro p n _ H H' U hU hle hc
  obtain ⟨r, J, h⟩ := SemistableCompatibility.wd_ex p SemistableCompatibility.jordan_rkLe_iff_and_rank_map_pow_eq_rkJ n H H' U hU hle (PadicHodge.semistable_of_crystalline hc)
  have hN := ((PadicHodge.weilDeligne_laws (p := p)).cris n H U r _ h).1.1 ⟨H', hle, hc⟩
  rw [hN] at h
  exact ⟨r, h⟩
