import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
theorem rigidInertiaSenConditions_of (jd : RigidityOfNilpotentPart) (zd : CommutingOperatorKillsHomology) (iw : RigidFamilyWeightStatement) (uu : RigidInertiaFamilyStatement) (bd : NilpotentOperatorBounded) (sn : BoundedCommutingOperatorStatement) (mb : MomentExistenceStatement) : WW := by
  intro p _ X G c1 c2 c3 gl H s Θ h r
  have nt := h.2.2.2.1
  obtain ⟨ν, a, b, -⟩ := SurfaceGroupOuterActions.jordanDecomposition_holds p X Θ nt
  obtain ⟨T, o, -⟩ := SurfaceGroupOuterActions.inducedOperatorExists_holds p X 0 ν b
  have c := (jd p X G c1 c2 c3 Θ nt r).1 ν a
  have k := zd p X G c1 c2 c3 gl 0 ν T b c o
  have u := uu p X G c1 c2 c3 gl H s Θ h r
  have d := bd p X H s Θ h ν T a b o k u
  have m := mb p X 0 ν T b o k fun V n hV => sn p X G c1 c2 c3 gl 0 ν T V n b c o d hV
  have i := iw p X G c1 c2 c3 gl Θ nt r
  have g := SurfaceGroupOuterActions.repDeformation_g1 SurfaceGroupOuterActions.openImage_an_holds SurfaceGroupOuterActions.inducedOperatorExists_holds SurfaceGroupOuterActions.se_holds₂ p X H s Θ h ν T a b o m i
  obtain ⟨w, f⟩ := SurfaceGroupOuterActions.uf_of_an_of_op_of_se SurfaceGroupOuterActions.openImage_an_holds SurfaceGroupOuterActions.inducedOperatorExists_holds SurfaceGroupOuterActions.se_holds₂ p X H s Θ h u g
  refine ⟨g, AbsoluteGrothendieck.HodgeTateJetWeights.weightCondition_eigenbases p H X.Q _ X.g (tp X.a) (tp X.b) w ⟨⟨X.odd, h.1, X.pro, ⟨_, _, _, surfaceSystem_top_of_isProPSurfaceGroup X.sf⟩,
    X.con.2.2.comp (h.2.1.prodMap continuous_id), g⟩, surfaceSystem_top_of_isProPSurfaceGroup X.sf, fun t l l' e e' => ?_, f⟩
    (SurfaceGroupOuterActions.jj_of_an_of_op_of_se SurfaceGroupOuterActions.openImage_an_holds SurfaceGroupOuterActions.inducedOperatorExists_holds SurfaceGroupOuterActions.se_holds₂ p X H s Θ h ν T a b o m i)⟩
  have := X.h2 (s t) (.mk' (fun x => .ofAdd (l x)) fun x y => e.2 x trivial y trivial) (.mk' (fun x => .ofAdd (l' x)) fun x y => e'.2 x trivial y trivial)
    (continuousOn_univ.1 e.1) (continuousOn_univ.1 e'.1)
  rw [h.2.2.1] at this
  exact this
end ProPGrothendieck.IR
