import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isHom_ab_comp_pr (X : SurfaceGroupLiftData p) {V : Subgroup X.F} {h : ℕ} {act : OpenInertiaAction p h} {ab : X.F → Fin h → ℤ_[p]}
    (hP : Pair p X.ρ V act ab) (i : Fin h) : IsHom p (V.comap X.pr) fun y => ab (X.pr y) i := by
  refine ⟨((hP.2.2.1 i).1).comp X.lift.2.2.1.continuousOn fun y hy => hy, fun x hx y hy => ?_⟩
  simp only [map_mul]
  exact (hP.2.2.1 i).2 _ hx _ hy

theorem fox_fundamental_formula_comap_pr (X : SurfaceGroupLiftData p) (V : Subgroup X.F) {h R : ℕ} {act : OpenInertiaAction p h} {ab : X.F → Fin h → ℤ_[p]}
    {b : Fin R → V.comap X.pr} {D : X.Ph → Fin R → padicIntMvPowerSeries p h}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} (hP : Pair p X.ρ V act ab)
    (hb : IsFreeProPBasis p (V.comap X.pr) R b)
    (hF : IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b
      Fin.elim0 D U) :
    ∀ y ∈ V.comap X.pr, dZ p (fun r => ab (X.pr (b r))) (D y) = th p (ab (X.pr y)) - 1 := by
  intro y hy
  exact AbsoluteGrothendieck.W71.Ch.dZ_foxDerivative_eq_th_sub_one hb (ab := fun y => ab (X.pr y)) (isHom_ab_comp_pr X hP) hF.1
    (fun r => by simpa using hF.2.1 r) hF.2.2.2.1 ⟨y, hy⟩

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
