import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.KernelStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.Construction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.KernelReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

namespace ProPGrothendieck.NodalFibres
open ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem nodalFibres_fy_holds : EdgesReadOnForms := by
  obtain ⟨ine, d0, d1, d2, d6, -, -, flo, sum, cov, cpl, quo, deep, gen⟩ := chowFormLimitsAgree_and_flowExistence_and_quotientTower
  have fa := fixedPointElementsNodalImage_of NodalCurveReduction.functionAndNormValues gen
  exact edgesReadOnForms_of_padicInertiaDescription fa (nodalCurveFixedElements_of_genusGrowth cov quo (sharpCount_of_flowExistence flo) genusGrowthRamifiedEdges_holds flowOverEdgeExists_holds (genusOneLevels_of_genusGrowthRamifiedEdges cov (NodalCurveReduction.sharpCount_of_flowExistence_cov flo cov) cpl quo (sharpCount_of_flowExistence flo) sum genusGrowthRamifiedEdges_holds) fa) deep ine d0 d1 d2 d6
theorem nodalFibres_ks_holds : EdgesStableAtSomePoint := edgesStableAtSomePoint_of_edgesReadOnForms SenTheoryCharts.ev_holds₂ ProPGrothendieck.SenTheoryCharts.cv_holds₂ base_coordinate_statement_holds weightCriterion_sy_holds chx_holds chartsAsValueSets_holds pj_holds
  (j_eq SurfaceActionLimitTower.C.tower_gridRelationsBaseChange weightCriterion_lo_holds (weightCriterion_br_of_ht_fb_hf PadicSimpsonCocycles.padicSimpson_ht PadicSimpsonCocycles.fb_holds₃ PadicSimpsonCocycles.fieldNaturality_holds) periodMatrixExists_holds periodRigidity_holds trn_holds) SurfaceActionLimitTower.C.good_places_holds nodalFibres_fy_holds
theorem nodalOpenImage_holds : NodalOpenImage := ko_of_f0_la_bi_fn curveTower_F0 (la_of_f0_l2 curveTower_F0 curveTower_L2) (levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM) (curveTower_FN curveTower_F0)
theorem nodalFibre_join (vc : GraphVertexFieldExists) (cb : NodalFibres.MarkedChangeOfConstants) : SurfaceActionLimitTower.CurveOrGraphOfCurves :=
  nodalFibre_FN SurfaceActionLimitTower.weights_fibres_criteria_and_nonInner_examples.2.2.2.1 (kn_of_ng_ks_ac_vg (ng_of_n1 (nodalFibre_N1 nodalFibres_tg_holds)) nodalFibres_ks_holds actionOnGraph_holds (vg_of_b1_ac_vc_cb_ko (curveTower_B1 SurfaceActionLimitTower.surfaceGroupActions_fu_holds familyTower_holds) actionOnGraph_holds vc cb nodalOpenImage_holds))
end ProPGrothendieck.NodalFibres
