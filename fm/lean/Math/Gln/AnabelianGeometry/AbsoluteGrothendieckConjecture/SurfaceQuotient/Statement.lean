import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement02

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def OpenSubgroupFormUnitIndex : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup G)) (W : Subgroup G) (g' : ℕ) (a' b' : Fin g' → W), ProP p G →
    SurfSys p ⊤ g a b → IsOpen (W : Set G) → SurfSys p W g' a' b' →
    ∃ u : ℤ_[p]ˣ, ∀ l l' : G → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' →
      om p a' b' l l' = (u : ℤ_[p]) * (W.index : ℤ_[p]) * om p a b l l'

def ShapiroFormSumOfTranslates : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (W W' : Subgroup F) (L : SurfaceTowerFloor p ρ W) (L' : SurfaceTowerFloor p ρ W') (π : padicIntMvPowerSeries p L'.h →+* padicIntMvPowerSeries p L.h)
    (m : ℕ) (t : Fin m → F), ProP p F → IsOpen (W : Set F) → IsOpen (W' : Set F) → W' ≤ W →
    (∀ w ∈ W, ∀ y ∈ W', w * y * w⁻¹ ∈ W') → 2 ≤ L.h → (∀ y ∈ W, L.ab y = 0 → y ∈ W') → Continuous π →
    (∀ y ∈ W', π (th p (L'.ab y)) = th p (L.ab y)) → (∀ q : Fin m, t q ∈ W) →
    (∀ w ∈ W, ∃! q : Fin m, (t q)⁻¹ * w ∈ W') →
    ∃ u : ℤ_[p]ˣ, ∀ (y y' : W) (z z' : W') (zt : Fin m → W') (k k' : L.P) (c' : L'.P) (c : Fin m → L'.P),
      (z : F) = y → (z' : F) = y' → L'.ab z = 0 → L'.ab z' = 0 → (∀ q : Fin m, L'.ab (zt q) = 0) →
      (∀ q : Fin m, (zt q : F) = t q * z * (t q)⁻¹) → L.IsCrossedHomChain y k → L.IsCrossedHomChain y' k' → L'.IsCrossedHomChain z' c' →
      (∀ q : Fin m, L'.IsCrossedHomChain (zt q) (c q)) →
      L.b k k' = (u : ℤ_[p]) • ∑ q : Fin m, th p (-L.ab (t q)) * π (L'.b (c q) c')

def RanksOfTower : Prop := TowerProperty p → InvariantRankDivisibleByIndex p

def DemushkinSurfaceQuotientOfSplitting : Prop := SubAuxiliaryStatement p → UniformWeightSurfaceGroups.SymAuxiliaryStatement p → UniformWeightSurfaceGroups.TowerProperty p → ShapiroFormSumOfTranslates p → SplittingProperty p →
    UniformWeights.FreeQuotientIsSurfaceGroup p → UniformWeights.DemushkinAllQuotientsSurfaceGroups p

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
