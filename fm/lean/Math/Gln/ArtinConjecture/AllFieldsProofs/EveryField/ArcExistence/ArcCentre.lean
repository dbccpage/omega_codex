import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentreRegularity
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

theorem arc_centre (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W (2 * D.b) S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∃ g₀ : PlainUniversalRingEmpty (OO W) D (2 * D.b), g₀ ∉ centreOf 𝔅 a S ∧
      ∀ Q : Ideal z.R, Q.IsPrime → centreOf 𝔅 a S ≤ Q.comap z.s → g₀ ∉ Q.comap z.s →
        ∃ 𝔯 : Ideal z.R, 𝔯.IsPrime ∧ 𝔯.comap z.s = centreOf 𝔅 a S ∧ 𝔯 ≤ Q := by
  filter_upwards [reg_centre 𝔅 a] with S ⟨hp, hle, hr⟩ 𝔣 z hz
  have hn : LocalAtP.TripodSolutions.IntegralHeckeFunctions.IsNorm (𝔅.P a (2 * D.b) 0 S) z.s :=
    ⟨hz.ker, hz.finite.to_isIntegral, fun β =>
      let ⟨c, b, hb, e⟩ := hz.frac β
      ⟨c, b, fun m => hb (RingHom.mem_ker.1 (hz.ker.symm ▸ m)), e⟩⟩
  obtain ⟨g₀, hg, cond⟩ := exists_conductor z.s.toRingHom hz.finite (centreOf 𝔅 a S) (hn.den hr)
  refine ⟨g₀, hg, fun Q hQ hCQ hgQ => ?_⟩
  have hk : RingHom.ker z.s.toRingHom ≤ centreOf 𝔅 a S := fun x m => hle (hz.ker ▸ m)
  exact down_of_conductor z.s.toRingHom (centreOf 𝔅 a S) hk g₀ hg cond Q hCQ hgQ

end ArtinAllFieldsProofs.ArcExistence
