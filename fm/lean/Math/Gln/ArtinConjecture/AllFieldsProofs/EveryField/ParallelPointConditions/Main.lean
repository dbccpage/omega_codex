import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.AdmissibleLetters
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.FirstParallelPoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.PurityAndSeparation
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
namespace ThetaMeasures.ParallelPointPuritySeparation
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP Filter
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [ArtinAllFields.EF.IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : ArtinAllFields.EF.Setting p} {A : D.Cls}

theorem parallelPointConditions_holds (X : ParallelLociChoices W A) {V} (loc : RankInduction₂.IsLocal V (genericBlockIdeal (OO W) D))
    (into : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, ∀ m, X.𝔱.families X.𝔜 a n b S m ≤ RankInduction₂.hecke (galois V (X.𝔜.pt a n) b S m)) : (X.ctx V).Ok where
  under := X.under
  segmentFamilies := X.segmentFamilies
  loc := loc
  into := into
  letter := letter X V
  line a n b := (X.line a n b).mono fun _ h => h.1
  first := first X V
  calm := purity_and_separation_conditions X loc into
  exchange s := X.exchange s

end ThetaMeasures.ParallelPointPuritySeparation
