import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.LevelBoundStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.CompositeSteps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AncestorEtaLevelBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ Φ : FamAtEveryPrime A, Φ.Big (ppKAtEveryPrime p) →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ → Φ.IsLiftingSection T τ q → ∀ l, ∃ m1, ∀ n, m1 ≤ l + n → ∀ x : Φ.I (l + n),
      Φ.PointTendsToClass (l + n) x (fun j => τ (f (l + n) j)) → ∀ᶠ t in NonprincipalUltrafilter, ∀ r b,
        ‖Φ.et l (ppAAtEveryPrime Φ l n x) t r b + Φ.φ0 l ((Φ.z 0).G.hy (fun δ => (Φ.M l).ab (q δ)) r b)‖ ≤
          (p : ℝ) ^ (-(l : ℝ))

end

end AbsoluteGrothendieck.LevelTower.Pp
