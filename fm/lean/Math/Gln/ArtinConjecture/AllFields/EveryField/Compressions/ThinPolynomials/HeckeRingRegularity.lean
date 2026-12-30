import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionUniqueness
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.SummandMaps
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.InnerPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.DiagonalLoci
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem frameFree_dataP (r) : FrameFree (plainDataHom (OO W) D n r) := CompressionFaces.forgetFrame_data r
theorem IsHighLevel.regAt (L : IsHighLevel X n b S) {𝔮} (i : RankInduction₂.Inner (X.Y n b S) 𝔮 (X.𝔜.pt 0 n)) : RegAt (RankInduction₂.hecke (X.Y n b S)) (RankInduction₂.hecke 𝔮) :=
  have : IsNoetherianRing (_ ⧸ RankInduction₂.hecke (X.Y n b S)) := by have := L.family.noeth 1; rwa [L.family.one] at this
  (i.smooth (Y := X.Y n b S) (X.𝔜.base 0 n) L.level L.unob (L.unob.at_of_std (JetComparison.std_blk (b := b))) rfl).1
theorem regAt_P (ok : X.Ok) : ∀ᶠ S in high A, IsHighLevel X n b S → Site X b S (X.B.P 0 n b S) →
    RegAt (RankInduction₂.hecke (X.Y n b S)) ((overK (X.B.P 0 n b S)).comap (plainDataHom (OO W) D n)) := by
  filter_upwards [Companions₂.ParallelLocusPoints.exists_leg ok.under 0 n b] with S ⟨𝔮, l⟩ L _
  rw [overK, ← l.lifts, comap_dataP_eq_hecke]; exact L.regAt { l.inner with toNice := l.nice }
theorem regAt_split (L : IsHighLevel X n b S) (j) : RegAt (RankInduction₂.hecke (X.Y n b S)) (RankInduction₂.hecke ((RankInduction₂.split D b j).locus (X.𝔜.pt 0 n) S)) ∧
    Reg X b S (RankInduction₂.hecke ((RankInduction₂.split D b j).locus (X.𝔜.pt 0 n) S)) :=
  have K := LociLemmas.ok_block_weight L.unob b
  have i : RankInduction₂.Inner (X.Y n b S) ((RankInduction₂.split D b j).locus (X.𝔜.pt 0 n) S) (X.𝔜.pt 0 n) :=
    ⟨K.nice fun _ => Set.empty_subset _, K.char _, K.t _, fun v _ _ l h => (l.ne (K.sep _ v (h _))).elim⟩
  ⟨L.regAt i, L.reg (L.regAt i) (by rw [Ideal.mem_comap, map_natCast]; exact i.char)⟩

end ArtinAllFields.EF.Rat.ThinPolynomials
