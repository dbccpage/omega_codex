import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.WeilLayerStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open Filter Topology AnabelianReciprocityLaw
open Eigenforms.Big (HasBigImage torelliPart)

variable (p : ℕ) [Fact p.Prime]

structure HasBigLevels {K : Type} [Field K] (X : Extension K) : Prop where
  bigImage : ∀ᶠ V : OpenNormalSubgroup X.Δ in atBot, 6 ≤ V.toSubgroup.index → ∀ (G : OpenSubgroup X.E)
    (α : G.toSubgroup →* MulAut V.toSubgroup), X.Δ ≤ G.toSubgroup →
    (∀ e y, (α e y).1 = MulAut.conjNormal e.1 y.1) → HasBigImage p α
  cyclotomic : ∀ᶠ e in 𝓝 1, e ∈ torelliPart p (MulAut.conjNormal : X.E →* MulAut X.Δ) →
    cyclotomicCharacter (AlgebraicClosure K) p (X.proj e).toRingEquiv = 1

def WeilHasBigLevels : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), IsWeil p g X → HasBigLevels p X

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
