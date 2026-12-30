import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.GaloisGenericBlockGerm
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem HartogsPoints.site (hV : RankInduction₂.IsLocal X.V (genericBlockIdeal (OO W) D)) (r : IsPlainRibbon X n b S) (U : IsUnobstructed₃ (X.𝔜.pt 0 n) S) (ba : JetLifting.Based S) {𝔭} (o : RealPair.Onto b S (X.B.P 0 n b S) 𝔭)
    (ch : (p : PlainUniversalRingEmpty (OO W) D n) ∉ 𝔭) (sm : SmoothAt (plainLocalToUniversal (OO W) D Empty n) (plainLocalIdeal (OO W) D 0 D.K.G) (plainSolutionIdeal (OO W) 0 D.K.G S) (overK 𝔭))
    (c : X.IsRegularParallelLift n b S 𝔭) : Site X b S 𝔭 := by
  have ⟨𝔮, N, k, H, _⟩ := c
  have h := blocky o
  obtain ⟨l, reg⟩ := germ U ba N k sm
  have fib (m) := l.trans (h.fibre hV S m)
  have le (m) : onC X.V S m n b ≤ X.C n b m S := le_sat r.1.prime
  refine ⟨o.prime, o.ge, ch, reg, fun m x hx => ?_, fun m => cut r.1 h.prime (le m) (pow_mem hV h.le) (fib m) (r.2 m).1, c, codim_one U ba N k H,
    fun _ => h.up hV U (by rwa [Ideal.mem_comap, map_natCast])⟩
  obtain ⟨u, hu, s, e⟩ := mem_fibre h.prime (fib m (r.1.one.le hx))
  exact ⟨u, hu, s, le m e⟩

theorem site (ok : X.Ok) (ribbonData : ∀ {n b}, IsSeg D 0 n b → ∀ᶠ S in high A, IsPlainRibbon X n b S) (s : IsSeg D 0 n b) :
    ∀ᶠ S in high A, Site X b S (X.B.P 0 n b S) ∧ ∀ b' ∈ [b, n + 1 + b], Site X b' S (X.B.Z 0 n b S) := by
  refine .and ?_ ?_
  · filter_upwards [ribbonData s, (X.𝔜.base 0 n).eventually_isUnobstructed.filter_mono high_le, JetLifting.far_based.filter_mono high_le, (RealPair.onto_P X.B s).filter_mono high_le,
      (RealPair.locus_P X.B n).filter_mono high_le, (RealPair.smooth_toK (X.B.isBase 0 n) (Lo.par_blk (b := b)) nofun fun _ => Lo.blk_core).filter_mono high_le,
      ok.calm s] with S r U ba o L sm c
    exact HartogsPoints.site ok.loc r U ba o (L b).p_mem.1 sm c.1
  · filter_upwards [eventually_all.2 fun i => ribbonData (RealPair.seg_leg s i), (X.𝔜.base 0 (n + n + 1)).eventually_isUnobstructed.filter_mono high_le, JetLifting.far_based.filter_mono high_le,
      (RealPair.onto_Z X.B s).filter_mono high_le, (RealPair.locus_Z X.B s).filter_mono high_le,
      (RealPair.smooth_toK (X.B.isBase 0 (n + n + 1)) (Lo.par_z (a := 0) s.le) nofun fun _ => Lo.z_core).filter_mono high_le, ok.calm s] with S r U ba o L sm c
    exact RealPair.leg_iff.2 fun i => HartogsPoints.site ok.loc (r i) U ba (o i) L.p_mem.1 sm (RealPair.leg_iff.1 c.2 i)

end ArtinAllFields.EF.Rat.ThinPolynomials
