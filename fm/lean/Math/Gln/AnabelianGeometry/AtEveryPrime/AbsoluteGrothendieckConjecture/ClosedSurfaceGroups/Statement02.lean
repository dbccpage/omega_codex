import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.InertiaProjectiveLifting (ActsOnFormByCyclotomicChar)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NoStableClassPassesToInertiaAtEveryPrime : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    (∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      NoStableNoncuspidalClassInExtension p π x → NoStableNoncuspidalClass p ρ x) ∧
    ∀ (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker)), SurfaceGroupGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ → SurfSys p ⊤ g a b →
      ActsOnFormByCyclotomicChar p ρ a b → NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker) → NoStableMaximalProcyclicClass p ρ

def ConditionDOfWAtCuspsGaloisGroupExtensionAtEveryPrime : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    ∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      OnlyWeightsZeroOne p ρ → ∀ c, ∃ ρ', IsSectionConjOverInertia p π ρ' ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ' (x c) ∧ AbsoluteGrothendieck.MagnusFoxCusps.DepthAll p ρ'

end

end AbsoluteGrothendieck.ClosedSurfaceGroups
