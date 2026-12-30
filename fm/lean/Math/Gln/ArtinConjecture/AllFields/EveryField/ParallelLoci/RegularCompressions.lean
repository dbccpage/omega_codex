import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
namespace ArtinAllFields.EF.ParallelLoci
open RankInduction₂ LocalAtP Filter
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls} {n b : ℕ}

theorem ParallelLociChoices.ok (X : ParallelLociChoices W A) {V} (loc : RankInduction₂.IsLocal V (genericBlockIdeal (OO W) D))
    (into : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, ∀ m, X.𝔱.families X.𝔜 a n b S m ≤ RankInduction₂.hecke (galois V (X.𝔜.pt a n) b S m)) : (X.ctx V).Ok :=
  ThetaMeasures.ParallelPointPuritySeparation.parallelPointConditions_holds X loc into

end ArtinAllFields.EF.ParallelLoci
