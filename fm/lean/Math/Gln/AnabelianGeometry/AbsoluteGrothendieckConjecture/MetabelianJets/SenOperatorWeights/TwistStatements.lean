import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TwistMatrixSenCommutation : Prop := ∀ (X : SurfaceGroupLiftData p) (M : OpenSubgroupAugmentationModule X) (v : X.F) (σ : X.H0),
    (∀ y, v * X.ρ σ y * v⁻¹ ∈ M.V ↔ y ∈ M.V) → (∀ y, v * y * v⁻¹ ∈ M.V ↔ y ∈ M.V) →
    ∃ (π : Fin M.h → Fin M.h → ℤ_[p]) (J J' : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
      (y : padicInertiaSubgroup p → Fin M.h → ℤ_[p]) (a : Fin M.h → ℂ_[p]) (θ : padicComplexPowerSeries p M.h → padicComplexPowerSeries p M.h),
      θ = psh p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) π ∧
      (∀ z ∈ M.V, M.ab (v * X.ρ σ z * v⁻¹) = ∑ i, M.ab z i • π i) ∧
      Function.Bijective (fun z : Fin M.h → ℤ_[p] => ∑ i, z i • π i) ∧ J * J' = 1 ∧
      (∀ τ : X.H0, y (τ : padicInertiaSubgroup p) = M.ab (X.ρ τ v * v⁻¹)) ∧ Prim p M.act y a ∧
      (∀ r, ∑ l, zA p (th p (M.δ l) - 1) * zA p (J l r) = θ (zA p (th p (M.δ r) - 1))) ∧
      Submodule.span (padicComplexPowerSeries p M.h) (Set.range fun k => (J.map (zA p)).mulVec fun r => θ (zA p (M.ρ k r))) =
        Submodule.span (padicComplexPowerSeries p M.h) (Set.range fun k r => zA p (M.ρ k r)) ∧
      ∀ z : Fin M.R → padicComplexPowerSeries p M.h, ∑ r, z r * θ (zA p (th p (M.δ r) - 1)) = 0 →
        ((J.map (zA p)).map (LogarithmicVectorField p M.N) + M.T * J.map (zA p) - J.map (zA p) * M.T.map θ).mulVec z =
          lg p a • (J.map (zA p)).mulVec z

def TwAOf_Cut : Prop := SenMatrixExists₂ p → Fun_Cut p → Sec_Cut p → Rel_Cut p → TwistMatrixSenCommutation p
def TwistedConjugationOfCommutation : Prop := TwistMatrixSenCommutation p → TwistedConjugationAction p

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule
