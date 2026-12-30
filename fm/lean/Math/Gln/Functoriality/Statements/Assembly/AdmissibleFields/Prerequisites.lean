import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.NonNormalExtensions
import Gln.Functoriality.Statements.Statements.AdmissibleFields.Prerequisites
namespace AdmissibleField
open SolubleTowers SolubleTowers.N
theorem prerequisites_holds (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Prerequisites₂ :=
  have O := ClosedImplications.SO.M.O hG
  have I := ClosedImplications.SO.M.I hG
  have Z := Cut.SO.M.Z hG
  have s1 := Cut.SO.M.s1 hG
  { O := O, I := I, Z := Z, smf := TotallyRealFunctoriality.smf I, dict := TotallyRealFunctoriality.dict, recS := O.op4.op3.recS, recT := O.op4.op3.recT, exT := O.op4.op3.exT
    hx := ClosedImplications.SO.M.hx hG, mb := TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hG), t1 := AutomorphicTensorProduct.finalT1 O.core, cmFirstTheorem := (TotallyRealFunctoriality.tensor O).2, uni := CMBaseChange.uni I
    h90 := CMBaseChange.principalSeriesOverTower_of_core O.core (AutomorphicTensorProduct.own O.core), w2 := CMBaseChange.w2I O.core O.tt2, hy := ClosedImplications.AutomorphicImplications.Top.hy hG, cx := TotallyRealFunctoriality.theoremC O
    twF := twF, cmp := cmp, qe := M.qe, art := art, xH := xH, xG := Sh.xG, mA := ClosedImplications.SO.M.mA hG, mB := ClosedImplications.SO.M.mB hG
    v1 := ClosedImplications.SO.M.v1 hG, vg := ClosedImplications.SO.M.vg hG, xU := ClosedImplications.SO.M.xU hG, monI := monI, mtE := mtE
    brQ := brQ eig monI (ClosedImplications.SO.M.vg hG), ac := ClosedImplications.SO.M.ac hG, arthur_clozel_induction_baseChange := ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG, nonunitaryCyclicTransfer := ClosedImplications.SO.M.nonunitary_of_hypothesis hG
    auxiliaryInput := ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hG, inftc := infTc I (TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hG)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds, infta := ClosedImplications.SO.M.infta hG
    bct := ClosedImplications.SO.M.bct hG, assembled_auxiliary_statement := ClosedImplications.SO.M.assembled_auxiliary_statement hG, tpt := ClosedImplications.SO.M.tpt hG, tpu := ClosedImplications.SO.M.tpu hG, c4 := ClosedImplications.SO.M.c4 hG
    tpall := ClosedImplications.SO.M.tpall hG, core := ClosedImplications.SO.M.core hG, wXa := wXa I, wXb := wXb I, wXt := wXt I, automorphicTransferInputs_holds := M.automorphicTransferInputs_holds
    model₂ := modelsInAlgClosure_of_towers twF, plD := plD I, ab := ClosedImplications.SO.M.ab hG, inf0 := ClosedImplications.SO.M.inf00 hG, ws := Cut.SO.M.ws hG, xw := Cut.SO.M.xw hG
    syA := syA, recSp := recSp Z, globL := globL, spt := Cut.SO.M.spt hG, xv := Cut.SO.M.xv hG, ex := Cut.SO.exactLifts hG
    ew := Cut.SO.weakLifts hG, mx := Cut.SO.M.mx hG s1, mw := Cut.SO.M.mw hG s1, aa := Cut.SO.M.aa hG Cut.g1A
    am := strongArtinRadical_holds I twF (Cut.SO.M.mw hG s1) (Cut.SO.M.aa hG Cut.g1A) (brQ eig monI (ClosedImplications.SO.M.vg hG)) (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG)
      (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.v1 hG) (ClosedImplications.SO.M.inf00 hG)
    t3n := t3n I Z (Cut.SO.M.spt hG) (recSp Z) (ClosedImplications.SO.M.tpu hG)
    baseChange_of_isobaric_sums := bCn I (Cut.SO.M.ws hG) (Cut.SO.M.xw hG) (Cut.SO.exactLifts hG) (Cut.SO.weakLifts hG)
    second_assembled_auxiliary_statement := Cut.SO.M.second_assembled_auxiliary_statement hG, nn := Cut.SO.nonNormal hG, ta := Cut.SO.tensorAll' hG, t4A := ClosedImplications.AutomorphicImplications.t4A hG, k67 := ClosedImplications.AutomorphicImplications.temperedAERankSixSeven_of hG
    nonunitaryTensor := ClosedImplications.AutomorphicImplications.Top.nonunitaryTensorDominance_of_hypothesis hG, sh0 := ClosedImplications.AutomorphicImplications.Top.sh0 hG, sym := ClosedImplications.AutomorphicImplications.Top.sym hG, sh := ClosedImplications.AutomorphicImplications.Top.sh hG
    exponentDictionary₂ := ClosedImplications.AutomorphicImplications.Top.exponentDictionary_of_hypothesis hG, jacS := ClosedImplications.AutomorphicImplications.jacS hG, jacT := ClosedImplications.AutomorphicImplications.jacT hG
    parU := _root_.ModusPonensForm.ConditionalMainTheorem.parU hG, jacB := _root_.ModusPonensForm.ConditionalMainTheorem.jacB hG, jacU := _root_.ModusPonensForm.ConditionalMainTheorem.jacU hG }
end AdmissibleField
