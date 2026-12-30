import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ppKAtEveryPrime {X : CtxAtEveryPrime p} : KapAtEveryPrime X := fun M0 _ M => 9 * M.R ^ 2 + M0.R.factorial + M.R + 9

def WeightZeroFormsKillEta₇AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ → Φ.IsLiftingSection T τ q → ∀ (i : ℕ) {ι : Type} [Fintype ι] (μ : ι → ℂ_[p])
    (l : ι → X.F → ℤ_[p]), (∀ r, IsHom p (Φ.V i) (l r)) →
    (fun v : Φ.V i => ∑ r, μ r * GaussFieldAbelConverse.zc p (l r v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V i) 0) →
    ∀ b, ∑ r, (Φ.z 0).G.io (μ r) * (Φ.z 0).G.hy (fun δ => ![l r (q δ)]) 0 b = 0

def EtaFormsFromLevelLimitAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ Φ : FamAtEveryPrime A, Φ.Big (ppKAtEveryPrime p) →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ → Φ.IsLiftingSection T τ q → ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsToClass m x (fun j => τ (f m j)) →
      ∀ i j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
        - Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero m x) a b * τ (f i j)

end

end AbsoluteGrothendieck.LevelTower.Pp
