import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.GoodChart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.Telescoping
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.CocycleValue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.DifferenceArgument
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Main

namespace ProPGrothendieck.SurfaceGroupOuterActions
theorem limit_tower_property_of_tower_levels (lk : B.LinearisedRelationProperties) (ek : B.PowerSeriesEvaluationSubalgebra) : SurfaceActionLimitTower.OpenImageImpliesWeights := have gr := wordGrading_of openImage_an_holds li_holds₂
  fh_of_sp_of_gr_of_nc_of_lk sp_holds₃ gr (A.nonscalarOffHandleTermExists_of_nonScalarLeadingTerm openImageDeformation_sk fm_holds₂ gr (A.sz_main sp_holds₃)) lk ek B.cc (B.gc openImage_an_holds rp_holds₂ lk B.ck) (B.cu B.ck B.cc) (nf_of_an_and_go openImage_an_holds) C.averaging_holds₂ (C.cm_of openImage_an_holds C.layerCohomology_holds)
theorem fl_of_fh (h : SurfaceActionLimitTower.OpenImageImpliesWeights) : SurfaceActionLimitTower.OpenImageCriterion := fun p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 u s =>
  have w := h p K Ω Q E F D g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 u s
  SurfaceActionLimitTower.weights_fibres_criteria_and_nonInner_examples.2.2.2.1 p K Ω Q E F D g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 u w.1 w.2
end ProPGrothendieck.SurfaceGroupOuterActions
