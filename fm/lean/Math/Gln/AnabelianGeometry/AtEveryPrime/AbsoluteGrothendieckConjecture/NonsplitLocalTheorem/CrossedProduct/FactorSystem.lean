import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.FactorSystem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def rdXAtEveryPrime {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (hπ : Continuous π)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkedGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x) (hW : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ) (hG : AbsoluteGrothendieck.L0.Good p ρ) :
    AbsoluteGrothendieck.L0.CtxAtEveryPrime p :=
  { H0 := InertiaOfOpenSubgroup p Γ, F := π.ker, iC := isCompact_iff_compactSpace.mp
      (isClosed_singleton.preimage hπ : IsClosed (π.ker : Set E)).isCompact, ρ := ρ, g := g, n := n,
    α := α, β := β, x := x, hyp := hM, w01 := hW, good := hG }

end

end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
