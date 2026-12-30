import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.Main
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable [Big D W]

theorem exists_arc (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W _ S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∃ C : CompleteFieldOverPadicComplex p, ∀ d ≠ (0 : z.R), ∃ ι : 𝕆 z.R →+* C⟦X⟧, restrictToBase ι d ≠ 0 ∧ (∀ c, restrictToBase ι (MC.const W _ c) = .C (algebraMap ℂ_[p] C (Ints.e c))) ∧
      z.SpecialisesPrimeAbove (centreOf 𝔅 a S) (ctr ι) ∧ ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V → IsArc (baseCoefficientHom (z.j u)) ι ∧
        (∀ dual i g, restrictToBase ι (An.chars 𝔣 z.g u dual i g) = .C (restrictToBase (ctr ι) (An.chars 𝔣 z.g u dual i g))) ∧ IsDisc u D.h ((z.rep !An.inP u).map (restrictToBase ι)) := by exact ArtinAllFieldsProofs.ArcExistence.exists_arc 𝔅 a

end ArtinAllFields.EF.Companions₂
