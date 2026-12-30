import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.ModuleStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def JetsAtTorsionPointAtEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} {c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B} (M : OneCuspModulePairAtEveryPrime p c) (lam : Fin (M.d + 1 + M.e) → ℂ_[p])
    (ζ : Fin (M.d + 1 + M.e) → ℂ_[p]) (Θ : Module.End ℂ_[p] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e))) : Prop :=
  ∃ (W : Subgroup c.F) (y : Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e)), W.Normal ∧ IsOpen (W : Set c.F) ∧ W ≤ M.V ∧
    ∀ k : ℕ, ∃ L0 : ℕ, ∀ φ : (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e)) →ₗ[ℂ_[p]] ℂ_[p],
      (∀ v : Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e), VanishesToOrderModuloSpan p (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F)) ζ k v → φ v = 0) →
      (∀ v : Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e), VanishesToOrderModuloSpan p (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F)) ζ k v → φ (Θ v) = 0) ∧
      (∀ v : Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e), φ ((PP Θ (k + 2) ^ L0) v) = 0) ∧
      ∀ w L : ℕ, (∀ v : Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e), φ (((Θ - (w : ℂ_[p]) • 1) ^ L) v) = 0) → ∀ z ∈ W,
        φ (Θ (vectorAtPoint p ζ (M.D z)) - (w : ℂ_[p]) • vectorAtPoint p ζ (M.D z)) =
          φ (Nil p (fun r : Fin M.R => M.ab (M.b r)) ζ (OpenSubgroupModule.lg p lam) y (vectorAtPoint p ζ (M.D z)))

def JetNilpotentPartFromFunctionsAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    NilpotentPartOnAllJets p c.ρ T → ∀ M : OneCuspModulePairAtEveryPrime p c, ∃ lam : Fin (M.d + 1 + M.e) → ℂ_[p], Lam p M.cc M.up lam ∧
    ∀ (t : Fin (M.d + 1) → padicComplexPowerSeries p (M.d + 1 + M.e)) (u : Fin M.e → padicComplexPowerSeries p (M.d + 1 + M.e)),
    isLogHodgeTateDecomposition p M.d M.e M.cc M.up t u → ∀ (n : ℕ) (ζ : Fin (M.d + 1 + M.e) → ℂ_[p]),
    (∀ i : Fin (M.d + 1 + M.e), ζ i ^ p ^ n = 1) →
    ∀ Θ : Module.End ℂ_[p] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e)),
      (∀ v : Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e), Θ v = Thc p M.cc t (M.T.map (shift p ζ)) 0 v) → JetsAtTorsionPointAtEveryPrime p M lam ζ Θ

def JetExtensionToWholeModuleAtEveryPrime : Prop := JetNilpotentPartFromFunctionsAtEveryPrime p → JetNilpotentPartFormulaAtEveryPrime p

end

end AbsoluteGrothendieck.DepthThreeToAllJets
