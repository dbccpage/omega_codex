import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.LevelStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def lm_Out : Prop := ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
    [T2Space Φ] [TotallyDisconnectedSpace Φ] (R : Subgroup Φ) (V : ℕ → Subgroup Φ)
    (L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]), ProP p Φ → IsCofinalOpenNormalTower R V → (∀ i : ℕ, V (i + 1) ≠ V i) → functionalsComeFromCrossedHoms p R V L →
    Fam R V (fun (i : ℕ) (r : Φ) => L r (cosetIndicator₂ p (V i) 1)) ∧ Fix R V (fun (i : ℕ) (r : Φ) => L r (cosetIndicator₂ p (V i) 1))

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
