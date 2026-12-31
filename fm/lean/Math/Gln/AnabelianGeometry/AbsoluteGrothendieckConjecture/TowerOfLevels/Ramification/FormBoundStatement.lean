import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.Main

namespace AbsoluteGrothendieck.W77.TowerRamification
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p)
def curvePointFormBound : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∃ cB : (M0 : Mod X) → Pt M0 → Mod X → ℝ,
  ∀ (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.IsGeneratedByLevelFunctions₂ T f →
    Φ.MapsGeneratorsToChain₆ a T f τ → (∀ τ' q, Φ.MapsGeneratorsToChain₆ a T f τ' → Φ.IsLiftSection T τ' q → PP Φ a T f τ' q) →
    ∀ (l : ℕ) (lam : X.F → ℤ_[p]) (la : Φ.J (l + 1) → ℂ_[p]), IsHom p (Φ.V (l + 1)) lam →
      (fun v : Φ.V (l + 1) => GaussFieldAbelConverse.zc p (lam v) - ∑ j, la j * form ((Φ.z (l + 1)).c j) ((Φ.M (l + 1)).ab v)) ∈
        Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V (l + 1)) 0) →
      ∀ y : Φ.J (l + 1) → ℂ_[p], Spec p (fun j => τ (f (l + 1) j)) y →
        ‖ap p la y‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cB (Φ.M 0) (Φ.z 0) (Φ.M l)) * ‖fun j => y (Φ.ι0 (l + 1) j)‖

end
end AbsoluteGrothendieck.W77.TowerRamification
