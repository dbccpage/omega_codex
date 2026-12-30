import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance instCpCapGroupAtEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) : ClosedNormalSubgroupData c.F :=
  ⟨ClosedSurfaceGroupGalois.Up.L0.Rad c.x, Subgroup.is_normal_topologicalClosure _, Subgroup.isClosed_topologicalClosure _⟩

def JetSpacesBasicFactsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → ∀ (W : Submodule ℂ_[p] (F → ℂ_[p])) (hW : IsStableFunctionSpace p T W),
    (∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ (S : Set (F → ℂ_[p])) = DifferencesInSpace p W) ∧
    (∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ) ∧ T f ∈ DifferencesInSpace p W ∧
      ((∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) → FactorsThroughCuspQuotient f → FactorsThroughCuspQuotient (T f))) ∧
    (∀ Φ ∈ CrossedHomsToDual p W, (∀ m : W, Φ m ∈ DifferencesInSpace p W) ∧ adT T W hW.st Φ ∈ CrossedHomsToDual p W) ∧
    ∀ f ∈ DifferencesInSpace p W, f ∈ Submodule.span ℂ_[p] {f' : F → ℂ_[p] | ∃ Φ ∈ CrossedHomsToDual p W, ∃ m : W, f' = Φ m}

def CuspPropertiesAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → CtxAtEveryPrime p c.ρ →
    ∀ W : Submodule ℂ_[p] (c.F → ℂ_[p]), IsStableFunctionSpace p T W → ∀ f ∈ DifferencesInSpace p W, ∀ i : Fin c.n,
      ((fun w : c.F => T f (w * c.x i) - T f w) =
        T (fun w : c.F => f (w * c.x i) - f w) + fun w : c.F => f (w * c.x i) - f w) ∧
      ((∀ w : c.F, f (w * c.x i) = f w) → FactorsThroughCuspQuotient f)

def CappedGroupContextAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B), CtxAtEveryPrime p c.ρ

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
