import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.CompositeSteps

namespace AbsoluteGrothendieck.W77.ClassPeriods
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AncestorEtaCloseToNegEta₄ : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ Φ : Fam A, Φ.Big (ppK p) →
    ∀ (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.IsGeneratedByLevelFunctions₂ T f → Φ.MapsGeneratorsToChain₆ a T f τ → Φ.IsLiftSection T τ q → ∀ l, ∃ m1, ∀ n, m1 ≤ l + n → ∀ x : Φ.I (l + n),
      Φ.PointTendsTo₆ (l + n) x (fun j => τ (f (l + n) j)) → ∀ᶠ t in NonprincipalUltrafilter, ∀ r b,
        ‖Φ.et l (ppA Φ l n x) t r b + Φ.φ0 l ((Φ.z 0).G.hy (fun δ => (Φ.M l).ab (q δ)) r b)‖ ≤
          (p : ℝ) ^ (-(l : ℝ))

end
end AbsoluteGrothendieck.W77.ClassPeriods
