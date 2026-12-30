import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.UltralimitField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AmalgamationUnitBall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AmalgamationQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Amalgamation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.PointTransfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Stability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Compactness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Locality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.GaussNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Splitting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Gluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AffinoidCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.MaximumPrinciple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Nonvanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.LowerBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Division
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.IdentityTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.BoundedConstant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.RationalOnLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Trace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.PrimitiveElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.CoefficientDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Rationality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.MeromorphicExample

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped IntermediateField
theorem a_of : AnalyticLinesImplications :=
  ⟨am_holds, mv_holds, fun a s _ => cpt_holds a s, spl_holds, approximationGlues_of_gaussNormOnDisc, cov_holds, loc_holds, tuple_locality_of_discCoverCompactness, maximum_principle_of_gaussNormOnDisc, nz_holds, lb_holds, div_holds, id_holds, rational_on_line_of_gaussNormOnDisc,
    fun a b _ => sumsOverFibre_of_locality a b, limitPlacesConjugate_of_maximum_principle, rat_of valuesAtPlaces_holds (prm_of_plc valuesAtPlaces_holds) (coordinatesOverSmallField_of_valuesAtPlaces valuesAtPlaces_holds)⟩
theorem a_head : ValuationRingsMaximalIdealSurvives ∧ RankOnePartOfValuation ∧ UltrametricFieldAmalgamation ∧ OutsideClosureIsMoved ∧ ST ∧ DiscCoverCompactness ∧ BoundedFunctionLocality ∧ BoundedTupleLocality ∧ GaussNormOnDisc ∧ PolePartSplitting ∧ ApproximationGlues ∧ GluingOverCover ∧ DiscDomainNormalFormMaximumPrinciple ∧ NonzeroAnalyticApproximation ∧ PolynomialLowerBound ∧ AnalyticDifferenceQuotient ∧ ApproximablePairStatement ∧ ApproximableIsRational ∧ MeromorphicOnLineIsRational ∧ SumsOverFibre ∧ LimitPlacesConjugate ∧ SubspaceFamilyIsAlgebraic ∧ LineThroughOneTExample := by
  have am := am_holds valuationRingsMaximalIdealSurvives_holds rankOnePartOfValuation_holds
  have mv := mv_holds am
  have st := st_holds ProPGrothendieck.SeriesGrowthTranscendence.standardPartFieldExists_holds
  have cpt := cpt_holds am st
  have gv := gaussNormOnDisc_holds
  have spl := spl_holds gv
  have gluing₂ := approximationGlues_of_gaussNormOnDisc gv spl
  have cov := cov_holds gv
  have loc := loc_holds mv cpt gluing₂ cov
  have nb := tuple_locality_of_discCoverCompactness cpt
  have mx := maximum_principle_of_gaussNormOnDisc gv spl
  have nz := nz_holds gv mx
  have lb := lb_holds gv mx nz
  have dv := div_holds gv mx
  have i := id_holds mx lb dv
  have rl := rational_on_line_of_gaussNormOnDisc gv gluing₂ cov mx i approximableIsRational_holds
  have trc := sumsOverFibre_of_locality loc nb
  have cj := limitPlacesConjugate_of_maximum_principle mx
  exact ⟨valuationRingsMaximalIdealSurvives_holds, rankOnePartOfValuation_holds, am, mv, st, cpt, loc, nb, gv, spl, gluing₂, cov, mx, nz, lb, dv, i, approximableIsRational_holds, rl, trc, cj,
    rat_of valuesAtPlaces_holds (prm_of_plc valuesAtPlaces_holds) (coordinatesOverSmallField_of_valuesAtPlaces valuesAtPlaces_holds) cj trc rl, lineThroughOneTExample_of_valuesAtPlaces valuesAtPlaces_holds⟩
theorem rat_holds : SubspaceFamilyIsAlgebraic := a_head.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem a_member : LineThroughOneTExample ∧ ¬ ForAllFunctionFieldCharts fun _ _ _ _ _ _ _ _ _ _ => False := by
  refine ⟨lineThroughOneTExample_of_valuesAtPlaces valuesAtPlaces_holds, fun h => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let C := ℂ_[3]
  let Ω := AlgebraicClosure (RatFunc C)
  let t : Ω := algebraMap (RatFunc C) Ω RatFunc.X
  have r : ∀ y : RatFunc C, algebraMap (RatFunc C) Ω y ∈ C⟮t⟯ := fun y => by
    have e : ∀ q : C[X], algebraMap (RatFunc C) Ω (algebraMap C[X] (RatFunc C) q) = aeval t q := fun q => by
      rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
    rw [IntermediateField.mem_adjoin_simple_iff]
    exact ⟨y.num, y.denom, by rw [← e, ← e, ← map_div₀, RatFunc.num_div_denom]⟩
  let _ : Algebra (RatFunc C) C⟮t⟯ := ((algebraMap (RatFunc C) Ω).codRestrict C⟮t⟯ r).toAlgebra
  have : IsScalarTower (RatFunc C) C⟮t⟯ Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic C⟮t⟯ Ω := .tower_top (K := RatFunc C) _
  refine h 3 C ?_ C Ω (RingHom.id C) t ∅ denseRange_id ((transcendental_algebraMap_iff (algebraMap (RatFunc C) Ω).injective).2 RatFunc.transcendental_X)
  rw [← map_natCast (algebraMap ℚ_[3] C), norm_algebraMap', Padic.norm_p]
end ProPGrothendieck.SurfaceActionLimitTower.A
