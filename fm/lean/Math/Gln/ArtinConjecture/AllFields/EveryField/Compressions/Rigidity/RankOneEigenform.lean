import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.ScalarExistence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.FlagComplex
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.RankOneScalars
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem exists_scal (dp : S.IsDeep) (hS : S.Large) (s) (χ : Chr n S 𝔱) : ∃ σ : Scal n S 𝔱, σ.IsCharacterScalars s χ :=
  ScalarExistence.scal (Nonempty.some (by apply RankOneLetters.nonempty_root; exact dp)) dp hS s χ

end ArtinAllFields.EF.Rat.CompressionRigidity
