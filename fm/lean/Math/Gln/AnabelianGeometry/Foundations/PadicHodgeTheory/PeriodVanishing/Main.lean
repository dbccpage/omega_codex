import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.DataExistence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Units
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.AnnihilatingPolynomial
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.LiftsOnTorsion
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ActionOnCover
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.RankBound
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Data
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Span
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.NormalClosure
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Irreducibility
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodVanishing.PeriodsOfLift
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Part02

namespace PadicSections.G.LocalCurveModels

theorem equivariantMapCount_of_statements (hG0 : PadicSections.G.SectionDatumSenTheory.G0) (hG4 : G4) (hN1 : N1) (hW2 : W2) (hU4 : U4)
    (hU5 : U5) (hK1 : K1) (hIL : CoverLatticeStatement) (hC3 : C3) (hBd : Bd) (hD2 : D2) (hY0 : Y0) (hU0 : U0)
    (hCT : DimensionCount₃) (hAI : IrreducibleMatrixSetStatement) (hC2 : C2) (hM9 : M9) (hTM : PadicSections.G.ArtinSchreierPicard.TM) : EquivariantMapCountStatement₂ :=
  have hDa : EquivariantMapCountData := mapCountData_of_parts annihilatingPolynomial_holds mapCountUnits_holds
    (weilCommutatorData_of_unipotentTwist hG0 hG4 hN1 hW2 hU4 hU5 hK1 hIL hC3 hBd (unipotentTwistProperty_holds hU5 hD2 hN1))
    (coverActionData_of_parts hU4 hU5 hN1) (latticeSpanData_of_parts hU4 hU5 hN1 hK1 hY0 hU0 hD2)
    (latticeSpanRankBound_of_parts hC3 hBd hG4 hU4 hK1 hTM)
  have hFu : SizeBounds₂ := sizeBounds_of_parts hCT hAI hC3 hBd hG4 (latticeHypotheses_of_mapCountData hDa) hU4 hK1
  have hSp : DoubleDifferenceSpanStatement := doubleDifferenceSpan_of_irreducibility (existsNormalExtensionField_holds hM9) twiceDegreeIrreducibility_holds hC2 hK1 hFu
  have hLf : StableLiftStatement := stableLiftStatement_holds hU4 hK1 hC2 hY0 hU0 hD2 hM9 hFu
  have hLg : TransferLiftPeriodsVanish := transferLiftPeriodsVanish_holds hCT hDa hFu hC3 hBd hG4 hU4 hK1
  equivariantMapCount_of_data hDa (tateModuleLift_of_data_of_parts hC3 hBd hG4 hU4 hK1 hCT hTM) thetaPart_eq_range_holds
    (fun d _ => mapCount_of_mapCountData hCT d hFu)
    (latticeTransfer_of_countData_of_tateModuleLift hCT hC2 hC3 hD2 hBd hG4 hU4 hK1 hFu hSp hLg hLf)

end PadicSections.G.LocalCurveModels
