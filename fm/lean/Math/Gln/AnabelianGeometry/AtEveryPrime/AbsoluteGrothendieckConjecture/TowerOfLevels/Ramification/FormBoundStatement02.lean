import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.FormBoundStatement02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02


namespace AbsoluteGrothendieck.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

def levelCurveFormBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ cB : (M0 : ModAtEveryPrime X) → PtAtEveryPrime M0 → ModAtEveryPrime X → ℝ,
  ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedWithMatrixAction T f →
    Φ.SendsGeneratorsToChain a T f τ → (∀ τ' q, Φ.SendsGeneratorsToChain a T f τ' → Φ.IsLiftingSection T τ' q → PPAtEveryPrime Φ a T f τ' q) →
    ∀ (l : ℕ) (lam : X.F → ℤ_[p]) (la : Φ.J (l + 1) → ℂ_[p]), IsHom p (Φ.V (l + 1)) lam →
      (fun v : Φ.V (l + 1) => GaussFieldAbelConverse.zc p (lam v) - ∑ j, la j * form ((Φ.z (l + 1)).c j) ((Φ.M (l + 1)).ab v)) ∈
        Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V (l + 1)) 0) →
      ∀ y : Φ.J (l + 1) → ℂ_[p], Spec p (fun j => τ (f (l + 1) j)) y →
        ‖ap p la y‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cB (Φ.M 0) (Φ.z 0) (Φ.M l)) * ‖fun j => y (Φ.ι0 (l + 1) j)‖

end

end AbsoluteGrothendieck.LevelTower.Rm
