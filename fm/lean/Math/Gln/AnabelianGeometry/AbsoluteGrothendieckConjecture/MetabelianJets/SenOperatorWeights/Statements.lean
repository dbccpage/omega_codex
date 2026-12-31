import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Jet_Cut : Prop := ∀ X : SurfaceGroupLiftData p, AugmentationJetsHodgeTate p X.ρ ∨ MetabelianJetsHodgeTate p X.ρ → ∀ M : OpenSubgroupAugmentationModule X, SemisimpleOnJets p M.toDat

def Ab_Cut : Prop := ∀ (X : SurfaceGroupLiftData p) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∃ (h : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (ab : X.F → Fin h → ℤ_[p]),
      Lat p act N ∧ Pair p X.ρ V act ab ∧ (∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) ∧
      ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ y, X.ρ σ y * y⁻¹ ∈ V) ∧
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p]), Pair p X.ρ V act ab →
      (∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) →
      (∀ (w : ℤ) (c : Fin h → ℂ_[p]), WtF p act w c ↔ (fun v : V => form c (ab v)) ∈ HomsOfWeight₂ p X.ρ V w) ∧
      (∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → ∃ c : Fin h → ℂ_[p], φ = fun v : V => form c (ab v)) ∧
      ∀ N : Matrix (Fin h) (Fin h) ℂ_[p], Lat p act N → ∀ b : ℕ, 1 ≤ b →
        Module.finrank ℂ_[p] (Module.End.eigenspace (Matrix.toLin' N) (-(b : ℂ_[p]))) = V.index * X.s (-(b : ℤ))

def Rel_Cut : Prop := ∀ (X : SurfaceGroupLiftData p) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∃ (R : ℕ) (b : Fin R → V.comap X.pr), IsFreeProPBasis p (V.comap X.pr) R b) ∧
    ∀ (h R f : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p]) (b : Fin R → V.comap X.pr)
      (D : X.Ph → Fin R → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (q : Fin f → X.Ph),
      Pair p X.ρ V act ab → (∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) → IsFreeProPBasis p (V.comap X.pr) R b →
      IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b Fin.elim0 D U →
      (∀ y : X.Ph, ∃! k, y * (q k)⁻¹ ∈ V.comap X.pr) →
      R = (2 * X.g - 2) * f + f + 1 ∧ h = (2 * X.g - 2) * f + 2 ∧ f = V.index ∧
      (∀ y ∈ V.comap X.pr, dZ p (fun r => ab (X.pr (b r))) (D y) = th p (ab (X.pr y)) - 1) ∧
      (∀ y : X.Ph, X.pr y = 1 → D y ∈ Submodule.span (padicIntMvPowerSeries p h)
        (Set.range fun k => D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹))) ∧
      (∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → padicIntMvPowerSeries p h, ∀ l,
        ∑ i, u i * D (q l * SenOperatorDepthTwo.w21_x X.gen * (q l)⁻¹) i = if l = k then th p (ab (X.pr (b r))) - 1 else 0) ∧
      (∀ ψ : Fin R → ℂ_[p], (∀ k, ∑ r, ψ r * GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff
        (D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) r)) = 0) ↔ ∃ c, ∀ r, ψ r = form c (ab (X.pr (b r)))) ∧
      ∀ (σ : X.H0) (k : Fin f), (σ : padicInertiaSubgroup p) ∈ act.G → X.ρt σ (q k) * (q k)⁻¹ ∈ V.comap X.pr →
        auxiliaryActionDatum p act U σ (D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹)) =
          (MvPowerSeries.C (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) * th p (ab (X.pr (X.ρt σ (q k) * (q k)⁻¹))) : padicIntMvPowerSeries p h) •
            D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹)

def ExOf_Cut : Prop := SenMatrixExists₂ p → Fun_Cut p → Sec_Cut p → Ab_Cut p → Rel_Cut p → MetabelianModulesExist p
def LocOf_Cut : Prop := KoszulAnyGenusOfSemisimpleJets p → KoszulWeightMultiplicityOfSemisimpleJets p → Ab_Cut p → Rel_Cut p →
    ∀ X : SurfaceGroupLiftData p, (∀ M : OpenSubgroupAugmentationModule X, SemisimpleOnJets p M.toDat) → HasEigenbasesAtTorsionPoints X
def TwOf_Cut : Prop := SenMatrixExists₂ p → Fun_Cut p → Sec_Cut p → Rel_Cut p → TwistedConjugationAction p
def ShOf_Cut : Prop := Fun_Cut p → Rel_Cut p → EigenbasisWeightCount p → ClassesStatement p → SeparatedSubgroupShrinking p
def ReductionToTorsionEigenbases : Prop := (∀ X : SurfaceGroupLiftData p, AugmentationJetsHodgeTate p X.ρ ∨ MetabelianJetsHodgeTate p X.ρ → HasEigenbasesAtTorsionPoints X) → NoNegativeWeightWithLift p →
    ThickLeavesTheorem p ∧ NoNegativeWeightOfMetabelianJets p ∧ AuxiliaryGroupStatement p

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule
