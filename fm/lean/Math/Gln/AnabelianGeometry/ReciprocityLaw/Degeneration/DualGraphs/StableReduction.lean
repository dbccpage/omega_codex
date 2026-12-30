import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.GaloisAction
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Curve
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.GoodReduction
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.SemistableReduction
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Nodal
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Existence
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.PrimitiveCover
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Separating
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Stabilisation
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.ToricRankGrowth
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.VanishingCycles.FiniteRamification

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter

theorem curveSkeleton : CurveSkeleton :=
  curveSkeleton_of lineSkeleton skeletonCover skeletonImage skeletonCusps

theorem nodalSkeleton : NodalSkeleton := nodalSkeleton_of curveSkeleton skeletonStable

theorem closedDualGraphs : ClosedDualGraphs :=
  closedDualGraphs_of curveSkeleton nodalSkeleton skeletonStable skeletonExact skeletonAction

theorem goodReductionCriterion : GoodReductionCriterion := goodReductionCriterion_of closedDualGraphs

theorem toricRankDrops : ToricRankDrops := toricRankDrops_of closedDualGraphs

variable {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem graphCharacters (dichotomy : Cuts.LocalDichotomy) (hX : X.IsHyperbolic)
    (hT : X.IsHodgeTate) : HasGraphCharacters X :=
  hasGraphCharacters hX (hasDualGraphs_of curveSkeleton nodalSkeleton skeletonStable skeletonExact
    skeletonAction dichotomy hX hT)

theorem hasUnitClass (hX : X.IsClosedSurface) (weights : ∀ᶠ u in cofinite, X.WeightsAt u) (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : X.HasUnitClass ℓ :=
  have ⟨_, hS, _, hμ, unit, powers⟩ :=
    exists_unit_on_powers hX (Levels.isOpenIn_squares hX.isHyperbolic) ℓ hℓ
  hasUnitClass_of_powers hX (closedDualGraphs K X hX) weights hS hμ unit powers

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
