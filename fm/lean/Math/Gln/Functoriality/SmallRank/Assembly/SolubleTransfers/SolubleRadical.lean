import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTransfers
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowersAtInfinity
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.ArtinDedekind
namespace SolubleTowers
open M
theorem M.automorphicTransferInputs_holds : AutomorphicTransferInputs := ⟨RamanujanSelberg.dnF, RamanujanSelberg.up, RamanujanSelberg.upS', RamanujanSelberg.rkL, RamanujanSelberg.rks, RamanujanSelberg.representationToFormClauses_holds, RamanujanSelberg.tr, RamanujanSelberg.t16, RamanujanSelberg.transportAlongFieldIso_holds⟩
theorem M.ab : ContragredientTransport := contragredientTransport_of_hypotheses automorphicTransferInputs_holds xU (lFac I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) mA mtE ArtinSatoTate.godementJacquetLFunction ArtinSatoTate.frobeniusContragredientCompat₂ (ArtinSatoTate.nonTriv ArtinSatoTate.openKer (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)) ArtinSatoTate.openKer
  ArtinSatoTate.roots ArtinSatoTate.hol (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)
theorem towers : Towers := fun F K _ _ _ _ _ _ h =>
  ⟨e3 I automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD I) twF tpt tpall (wXt I) infta F K h, e4 I automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD I) twF tpu c4 core infta F K h,
    e5 ab (modelsInAlgClosure_of_towers twF) strongArtinTower_holds v1 vg inf00 twF F K h⟩
theorem radical' : Radical := radical ab (modelsInAlgClosure_of_towers twF) strongArtinTotallyReal_holds inf00
end SolubleTowers
