import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImage

namespace ProPGrothendieck.SurfaceGroupOuterActions
theorem metabelian_and_weightsZeroOne_and_noFixedCyclicClass : InducedOperatorMultiplication ∧ WW ∧ NoFixedCyclicClass := by
  have gr := wordGrading_of openImage_an_holds li_holds₂
  have sp := sp_holds₃
  have nc := A.nonscalarOffHandleTermExists_of_nonScalarLeadingTerm openImageDeformation_sk fm_holds₂ gr (A.sz_main sp_holds₃)
  have lk := B.lk
  have ek := B.ek
  have cc := B.cc
  have gc := B.gc openImage_an_holds rp_holds₂ lk B.ck
  have cu := B.cu B.ck B.cc
  have av := C.averaging_holds₂
  have cm := C.cm_of openImage_an_holds C.layerCohomology_holds
  have an := openImage_an_holds
  have rp := rp_holds₂
  have op := inducedOperatorExists_holds
  have ha := C.layerCohomology_holds
  have eg := C.senEigenvectors_of_senTheoryOnInertia se_holds₂
  have dc := B.dc an
  have ar := B.ar rp (A.co_of' A.c1_main (A.c3_main gr (A.n1_of openImageDeformation_sk gr sp (nc (A.nonScalarLeadingTerm_of_noProjectiveDeformation an rp gr openImageDeformation_k0 A.padicCharacterCoordinates_holds (A.noProjectiveDeformation_of_hypothesis sp))) (A.evenSymplecticOffHandleTerm_of_wordGrading openImageDeformation_sk fm_holds₂ gr)) (A.sz_main sp) sp))
    (B.ld an rp lk B.ck gc) ek lk (B.hr lk)
  have id := B.id_of an rp ek lk B.ck gc
  have th := B.th rp ek lk (B.hr lk)
  have yf := B.yf rp ek lk
  have go := B.go an li_holds₂ rp ar id th yf ek dc
  have sf := C.stableFunctionSpaceDescent_of_senEigenvectors an se_holds₂ eg
  have zw := C.integralWeightsOnJets_of_inducedOperatorExists an op ha cm
  have mb := mb_of_an_of_rp_of_op_of_ni an rp op (derivation_property_of_familyThickening an rp op (B.kf an rp op cu B.ck (B.ka an cc) (B.kb an li_holds₂ dc) dc) ar id th yf (mi_of_rp rp))
  exact ⟨mb, weightsZeroOneOfRigid_of_integralEigenvalues op jordanDecomposition_holds mb
    (C.powerTraceOfRigid_of_layerTraceBound (C.largeOrbitsLoewyLength_of_orbit_bounds C.o1_holds (C.o2_of an go)) ha av (C.senTraceDuality_of_layerCohomology ha) (C.layerTraceBound_of_padicSimpsonCocycles (C.lp_of se_holds₂ C.adaptedBasisExists_holds₂ (C.lc_of C.l1_holds)).1 C.hs_holds C.basisDualToPoints_holds ha)) (C.integralEigenvaluesOfRigid_of_layerCohomology os_holds ha av)
    (C.g1_of an op sf cm zw) (C.jj_of_an_of_op_of_sf_of_cm_of_zw_of_jn an op sf cm zw (C.leftMulVanishesOnNonzeroWeights_of_layerCohomology an op ha cm)) (C.uniformSenWeights_of_senEigenvectors ha C.invariantHomomorphismsExtend_holds av eg), nf_of_an_and_go openImage_an_holds go⟩
end ProPGrothendieck.SurfaceGroupOuterActions
