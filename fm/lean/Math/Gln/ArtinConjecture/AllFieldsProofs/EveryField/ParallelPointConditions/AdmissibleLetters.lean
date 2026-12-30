import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InductiveData
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Defs
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.ParallelPointPuritySeparation
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP Filter
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [ArtinAllFields.EF.IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : ArtinAllFields.EF.Setting p} {A : D.Cls}

theorem letter (X : ParallelLociChoices W A) (V : ℕ → Ideal (𝔹 (OO W) D)) : ∀ n, ∀ᶠ S in high A, ∀ T ∈ (X.ctx V).Z n S, ((X.ctx V).𝔱.fr n S).IsLetter T :=
  fun n => Eventually.of_forall fun S => Set.forall_mem_range.2 ((X.𝔷.zetaAlphabet true S).letter n)

end ThetaMeasures.ParallelPointPuritySeparation
