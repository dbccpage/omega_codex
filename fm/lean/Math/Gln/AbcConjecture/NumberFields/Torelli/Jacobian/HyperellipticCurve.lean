import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.CurveForm
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.CurveConnected

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

open Abel.OddHyperelliptic Abel.CurveAtlas Abel.ChartInfinity Abel.CurveForm in
private theorem connectedSpace_points (g : ℕ) : ConnectedSpace (Points g) := by
  refine Abel.CurveConnected.connectedSpace_of_isPreconnected (U := (chartInfinity g).source) ?_ fun P hP => hP
  rw [← (chartInfinity g).symm_image_target_eq_source, chartInfinity_target]
  exact (convex_ball _ _).isPreconnected.image _ (chartInfinity g).continuousOn_symm

open Abel.OddHyperelliptic Abel.CurveAtlas in
private noncomputable def curveSurf (g : ℕ) : Surf :=
  letI := locallyCompactSpace_affine g
  letI := chartedSpace g
  letI := connectedSpace_points g
  letI := isManifold g
  Surf.mk (Points g)

open Abel.OddHyperelliptic Abel.CurveAtlas Abel.CurveForm in
private theorem chartCoeff_form_eq_coefOf (g : ℕ) (hg : 1 ≤ g) (R : Points g) {z : ℂ} (hz : z ∈ (chartOf R).target) :
    (curveSurf g).rd 1 0 (form g) R z = coefOf g R z := by
  simp only [Surf.rd, Surf.pull, Surf.jac, Surf.loc, zpow_one, zpow_zero, mul_one]
  exact form_mul_deriv hg R hz

open Abel.OddHyperelliptic Abel.CurveAtlas Abel.CurveForm in
private theorem chartCoeff_form_eventuallyEq (g : ℕ) (hg : 1 ≤ g) (R : Points g) :
    (curveSurf g).rd 1 0 (form g) R =ᶠ[𝓝 ((curveSurf g).pt R)] coefOf g R := by
  have hz : (curveSurf g).pt R ∈ (chartOf R).target := (chartOf R).map_source (mem_chartOf_source R)
  filter_upwards [(chartOf R).open_target.mem_nhds hz] with z hz' using chartCoeff_form_eq_coefOf g hg R hz'

open Abel.OddHyperelliptic Abel.CurveAtlas Abel.CurveForm in
theorem Abel.oddCurve_proof [UptoEnergy] : OddCurve := by
  intro g hg
  refine ⟨curveSurf g, (OnePoint.infty : Points g), form g, fun R => ?_, fun R => ?_, fun R => ?_⟩
  · have hz : (curveSurf g).pt R ∈ (chartOf R).target := (chartOf R).map_source (mem_chartOf_source R)
    exact ((hasForm_chartOf hg R).analyticAt _ hz).congr (chartCoeff_form_eventuallyEq g hg R).symm
  · have hz : (curveSurf g).pt R ∈ (chartOf R).target := (chartOf R).map_source (mem_chartOf_source R)
    exact (((hasForm_chartOf hg R).analyticAt _ hz).congr (chartCoeff_form_eventuallyEq g hg R).symm).meromorphicAt
  · change meromorphicOrderAt ((curveSurf g).rd 1 0 (form g) R) ((curveSurf g).pt R) = _
    rw [meromorphicOrderAt_congr ((chartCoeff_form_eventuallyEq g hg R).filter_mono nhdsWithin_le_nhds)]
    exact meromorphicOrderAt_coefOf hg R

end AbcNumberFields.Torelli
