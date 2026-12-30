import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateJetWeights

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
theorem weightsZeroOneOfRigid_of_integralEigenvalues (op : InducedOperatorExists) (jd : FamilyJordanDecomposition) (mb : InducedOperatorMultiplication) (uu : PowerTraceOfRigid) (iw : IntegralEigenvaluesOfRigid) (g1 : G1) (jj : UniformWeightsOfMetabelian) (uf : UniformSenWeights) : WW := by
  intro p _ X H s Θ h r
  obtain ⟨ν, a, b, c⟩ := jd p X Θ h.2.2.2.1
  obtain ⟨T, o, -⟩ := op p X 0 ν b
  have u := uu p X H s Θ h r
  have m := mb p X ν T b (c r) o
  have i := iw p X Θ h.2.2.2.1 r u
  have g := g1 p X H s Θ h ν T a b o m i
  obtain ⟨w, f⟩ := uf p X H s Θ h u g
  refine ⟨g, AbsoluteGrothendieck.HodgeTateJetWeights.weightCondition_eigenbases p H X.Q _ X.g (tp X.a) (tp X.b) w ⟨⟨X.odd, h.1, X.pro, ⟨_, _, _, surfaceSystem_top_of_isProPSurfaceGroup X.sf⟩,
    X.con.2.2.comp (h.2.1.prodMap continuous_id), g⟩, surfaceSystem_top_of_isProPSurfaceGroup X.sf, fun t l l' e e' => ?_, f⟩ (jj p X H s Θ h ν T a b o m i)⟩
  have := X.h2 (s t) (.mk' (fun x => .ofAdd (l x)) fun x y => e.2 x trivial y trivial) (.mk' (fun x => .ofAdd (l' x)) fun x y => e'.2 x trivial y trivial)
    (continuousOn_univ.1 e.1) (continuousOn_univ.1 e'.1)
  rw [h.2.2.1] at this
  exact this
theorem limit_tower_property_of_relative_sen (h : FrattiniActionImplications) (an : LogarithmConvergenceBounds) (se : SenTheoryOnInertia) (lo : InertiaRepresentationBound) (jd : FamilyJordanDecomposition) (iw : IntegralEigenvaluesOfRigid) (wh : RelativeSenInput) : SurfaceActionLimitTower.OpenImageImpliesWeights := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c⟩ := h
  have li := a1 an
  have rp := a2 an
  have gr := a3 an li
  have ar := a8 rp (a6 gr (a5 an rp gr (a4 an rp gr))) (a7 an rp).1
  obtain ⟨th, yf, mi, cu⟩ := a9 rp
  obtain ⟨nf, ob⟩ := b2 an (b1 an li rp ar (a7 an rp).2 th yf)
  have op := b3 an rp
  obtain ⟨g1, jj, uf⟩ := b8 an op se
  exact c wh se (b9 op jd (b6 an rp op (b5 an rp op (b4 an li rp op cu) ar (a7 an rp).2 th yf mi)) (b7 an se lo ob) iw g1 jj uf) nf
end ProPGrothendieck.SurfaceGroupOuterActions
