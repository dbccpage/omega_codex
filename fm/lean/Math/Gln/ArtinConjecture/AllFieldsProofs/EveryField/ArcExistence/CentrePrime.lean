import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentreLocus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem centre_prime (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) :
    ∀ᶠ S in RankInduction₂.high A, (centreOf 𝔅 a S).IsPrime ∧ 𝔅.P a (2 * D.b) 0 S ≤ centreOf 𝔅 a S :=
  (centre_locus 𝔅 a (2 * D.b)).filter_mono inf_le_left

end ArtinAllFieldsProofs.ArcExistence
