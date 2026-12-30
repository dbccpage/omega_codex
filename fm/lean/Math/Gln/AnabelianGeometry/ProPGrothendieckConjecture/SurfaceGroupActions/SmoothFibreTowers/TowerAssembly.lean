import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Main

namespace ProPGrothendieck.SurfaceActionLimitTower.J
section
open ProPGrothendieck.NodalCurveReduction
theorem chowFormLimitsAgree_and_flowExistence_and_quotientTower : NodalCurveReduction.InertiaAtMarkedPoint ∧ NodalLayerExists ∧ NodalLayerPointsFunctions ∧ NodalLayerDegrees ∧ NodalLayerChowForm ∧ J.LayerChowDataExists ∧ ChowFormLimitsAgree ∧ FlowExistence ∧ GraphSumStatement ∧ NodalCurveReduction.CoveringStatement₂ ∧ AuxiliaryGraphStatement ∧ NodalCurveReduction.QuotientStatement ∧ DeepLayerStatement ∧ NodalCurveReduction.DualisingSheafSections := by
  have ev := SenTheoryCharts.ev_holds₂
  have n := functionAndNormValues
  have flo := flowExistence_proof
  have sum := graphSumStatement_of_flowExistence flo
  have cov := cov_of_flowExistence flo
  have gen := dualisingSheafSections_of_flowExistence flo
  have cpl := cpl_of_flowExistence_cov flo cov
  have quo := quo_of_loc loc_holds₂
  have deep := deep_of_quo_cov_sharpCount_cpl_big quo cov (sharpCount_of_flowExistence_cov flo cov) cpl (big_of_sum_cov sum cov)
  have all := all_sections_of_dualisingSheafSections gen
  have nbp := noBasePoint_of_flowExistence n flo gen
  have lag := lagrangianStatement_of_noBasePoint n flo sum gen nbp
  have pen := pencilStatement_of_noBasePoint n flo sum gen nbp
  have chx := chx_of_noBasePoint_ch1 n flo sum gen nbp (ch1_of_nrm n)
  have g1 := ga1_of_gb1_gb2 gb1_holds gb2_holds
  have g2 := ga2_of_ga1_gb3 g1 (gb3_of_ga1 g1)
  have g3 := ga3_of_ga1_ga2 g1 g2
  have lat := lat_of_ga1_ga2 g1 g2
  have reg := reg_of_rg0_rg1_rg2_rg3 rg0_holds (rg1_of_rg0 rg0_holds) rg2_holds (rg3_of_rg2 rg2_holds)
  have chr := chr_of_nrm_ga1_ga2_reg n g1 g2 reg
  have cnt := cnt_of_nrm_ga1_ga2_lat_reg_chr n g1 g2 lat reg chr
  have lrs := lrs_of_nrm_ga1_ga2_ga3_reg_chr n g1 g2 g3 reg chr
  have rdn := reductionNodesStatement_of_nrm_ga1_reg_chr_cnt_con n g1 reg chr cnt (con_of_nrm_ga1_reg_chr_lrs n g1 reg chr lrs)
  have red := red_of_reduction_statements n (ga0_of_gb1_gb2 gb1_holds gb2_holds) g3 tre_holds reg chr (sheetsStatement_of_lrs n g1 g3 reg chr cnt lrs) (reductionGraphStatement_of_nrm_ga1_reg_chr_cnt n g1 reg chr cnt) rdn (reductionActionStatement_of_nrm_ga1_reg_chr_cnt n g1 reg chr cnt)
    (reductionDifferentialsStatement_of_reductionNodes n reg chr cnt gen lat (frm_of_nrm_ga1_reg_chr_cnt n g1 reg chr cnt) rdn)
  have per := per_of_nrm_gen n gen
  have ges := nodalCurveLimits_of_residueCurvesAndSheets n gen SeriesGrowthTranscendence.t_head.2.2.2.1 uk_holds₂ (ult_of_nrm_gen_ul1 n gen (ul1_of_nrm n)) overValuationSubring changeOfScale_holds₂ per (residueCurvesAndSheets_of_genericityStatement n gen all red deep (genericityStatement_of_affineModelExists n flo sum gen nbp lag pen (nodalLimitStatement_of_lagrangian_pencil lag pen multiplicityFromSet₂) (affineModelExists_of_functionAndNormValues n)))
  have a := embeddedFunctionFieldPlaces_holds
  have b := vertexFunctionFields_holds
  have c := ramificationIndexEqStabilizerIndex_of_places a
  have d0 := dc0_of_vertexFunctionFields_sd0_sd1 ine b (existsUnnodedCoverLayer_of_vertexFunctionFields a b) (coverLayerPointsFromPlaces_of_vertexFunctionFields a b)
  have d1 := dc1_of_vertexFunctionFields_sd1 a b (coverLayerPointsFromPlaces_of_vertexFunctionFields a b)
  have d2 := dc2_of_dc1_sd2 n a b c d1 (coverComponentDegrees_of_ramificationIndex n a b c d1)
  have d3 := dc3_of_dc1_sd3 n a b c (ordResidueByLogDeriv_of_functionAndNormValues n) d1 (coverLayerFormsCriterion_of_ordResidueByLogDeriv n ine gen a b c (ordResidueByLogDeriv_of_functionAndNormValues n) d1)
  have d6 := nodalLayerChowForm_of_layerForms ev n gen all unq_holds₂ pen sum chx deep d1 d2 d3
  have lcs := lcs_of_nodalCurveLimits_chowFormLinearFactors A.a_head.2.2.2.2.1 SeriesGrowthTranscendence.t_head.2.2.2.2.2.1 SeriesGrowthTranscendence.t_head.2.2.2.2.2.2.2.1 ges (chowFormLinearFactors_of_multiplicityFromSet_unq multiplicityFromSet₂ unq_holds₂) d0 d2
    (dc5_of_dc1_dc2_dc3_dc4 ev n PadicSimpsonCocycles.padicSimpson_ht PadicSimpsonCocycles.ub_holds PadicSimpsonCocycles.fb_holds₃ PadicSimpsonCocycles.padicSimpson_r1 PadicSimpsonCocycles.padicSimpson_r2 changeOfScale_holds₂ d1 d2 d3 (dc4_of_dc1 n a b d1)) (dc7_of_dc1_dc2_dc6 n gen per (chu_of_pencilStatement_unq n sum gen all pen unq_holds₂) deep d1 d2 d6)
  exact ⟨ine, d0, d1, d2, d6, chx_of_gen_deep_chx_rad_dc0_dc2_dc6 gen deep chx (rad_of_nrm_gen n gen) d0 d2 d6, lcs, flo, sum, cov, cpl, quo, deep, gen⟩
end
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles
theorem chx_holds : LayerChowDataExists := chowFormLimitsAgree_and_flowExistence_and_quotientTower.2.2.2.2.2.1
theorem chowFormLimitsAgree_holds : ChowFormLimitsAgree := chowFormLimitsAgree_and_flowExistence_and_quotientTower.2.2.2.2.2.2.1
theorem periodMatrixExists_holds : PeriodMatrixExists := periodMatrixExists_of ev_holds₂ padicSimpson_ht fb_holds₃ (weightCriterion_hc_of_hf fieldNaturality_holds) weightCriterion_sy_holds
theorem periodRigidity_holds : PeriodRigidity := j_rig A.a_head.2.2.2.2.1 chowFormLimitsAgree_holds
theorem trn_holds : DeepLayerFormTransport := smoothFibreTransport_of ev_holds₂ weightCriterion_kt_holds padicSimpson_ht fb_holds₃ weightCriterion_sy_holds (weightCriterion_ts_of_hf fieldNaturality_holds)
theorem chartFrameProjector_holds : FIL := j_fil ex_holds₂ la_holds₂ ev_holds₂ ku_holds₂ mo_holds₂ be_holds ch_holds₂
theorem chartsAsValueSets_holds : ChartsAsValueSets := chartsAsValueSets_of ev_holds₂ A.a_head.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem fl_holds₃ : SurfaceActionWeightCriterion.CornerKernelWeightZero := weightCriterion_fl_of_ht_fb_hf padicSimpson_ht fb_holds₃ fieldNaturality_holds
theorem pj_holds : ChartFormLimit := chartFormLimit_of_chartMatrixFunction ev_holds₂ C.tower_gridRelationsBaseChange C.nrm_holds₂ weightCriterion_sy_holds weightCriterion_lo_holds weightCriterion_ro_holds (weightCriterion_br_of_ht_fb_hf padicSimpson_ht fb_holds₃ fieldNaturality_holds) periodMatrixExists_holds chowFormLimitsAgree_holds periodRigidity_holds trn_holds chartFrameProjector_holds (j_phi weightCriterion_sy_holds weightCriterion_wk_holds weightCriterion_lo_holds weightCriterion_ro_holds weightCriterion_se_holds chartFrameProjector_holds)
theorem frattiniTowerStatements_holds : FrattiniTowerStatements := by
  obtain ⟨ine, d0, d1, d2, d6, -, -, flo, sum, cov, cpl, quo, deep, gen⟩ := chowFormLimitsAgree_and_flowExistence_and_quotientTower
  have fa := fixedPointElementsNodalImage_of NodalCurveReduction.functionAndNormValues gen
  have fn := nodalCurveFixedElements_of_genusGrowth cov quo (sharpCount_of_flowExistence flo) genusGrowthRamifiedEdges_holds flowOverEdgeExists_holds (genusOneLevels_of_genusGrowthRamifiedEdges cov (NodalCurveReduction.sharpCount_of_flowExistence_cov flo cov) cpl quo (sharpCount_of_flowExistence flo) sum genusGrowthRamifiedEdges_holds) fa
  exact fun p _ Y => ⟨j_lev weightCriterion_sy_holds p Y, smt_of_kt_of_tw weightCriterion_kt_holds weightCriterion_tw_holds p Y, j_fix fa fn deep ine d0 d1 d2 d6 p Y, fun k _ _ _ => C.allTowerConclusion_holds p k Y.Q _ _⟩
end ProPGrothendieck.SurfaceActionLimitTower.J
