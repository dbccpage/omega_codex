import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped Classical Matrix

def Head : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ},
    ∀ᶠ S in far A, ∀ 𝔭 : Ideal (𝒰 O D.K n), 𝔭.IsPrime → sols O n S ≤ 𝔭 → (p : 𝒰 O D.K n) ∉ 𝔭 →
      SmoothAt (plainToLadder O D n) (plainSolutionIdeal O 0 D.K.G S) (sols O n S) 𝔭

end ArtinAllFieldsProofs.LiftingAtP
