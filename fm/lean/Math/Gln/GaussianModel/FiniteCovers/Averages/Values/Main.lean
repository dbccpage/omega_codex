import Gln.GaussianModel.FiniteCovers.Averages.Values.LawsWithoutDiffusion
import Gln.GaussianModel.FiniteCovers.Averages.Values.ThickStrips
import Gln.GaussianModel.FiniteCovers.Square.PlaneExistence
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main

namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

instance (T : SlidingFunctions.Tower D Z) [H : HasLieCurves T] : LieValues T where
  norm q := let ⟨_, c, _⟩ := H.out q; c.norm.imp fun _ h => ⟨h.1, h.2.mono fun _ h m f => h m f.fineIn⟩
  crossing q := let ⟨_, c, g⟩ := H.out q; c.crossing.mono fun _ k m f t h a ε b ξ c d p e => k m f.fineIn t h a ε b ξ c d p (g p e)
  thin q A := let ⟨_, c, g⟩ := H.out q; (c.thin A).imp fun _ h => h.mono fun _ k m f t ξ a p e => k m f.fineIn t ξ a p (g p e)
  pairing q := let ⟨_, c, _⟩ := H.out q; c.pairing.imp fun _ h => ⟨h.1, h.2.mono fun _ h m f => h m f.fineIn⟩
  midpoint q := let ⟨_, c, _⟩ := H.out q; c.midpoint.imp fun _ h => ⟨h.1, h.2.mono fun _ h m f => h m f.fineIn⟩

namespace Stage
variable (S : Stage L Z)

theorem isCurveOf {Z' : Flow} (q : Onto Z Z') (lie : Z'.Lie) {ι} (h : HasNoDiffusionPart (S.curve q lie).energy ι) :
    IsCurveOf S.T.toFrobenius q Neutral (S.curve q lie) where
  sharp := inferInstance
  frob := S.frob_curve q lie
  isPart p U m := by simpa using S.T.isPart p (m.preimage q.measurePreserving.1)
  noDiffusion := ⟨ι, h⟩
  translates g := q.surjective.forall.2 fun u =>
    have i := S.inside_curve q lie
    ⟨_, (S.E.act u).toPartialRankEmbedding, fun _ n => ⟨S.E.act.constants_le n, S.E.act.const u n⟩, fun _ _ o m => ⟨Galois.SubField.perm_mem _ g (i.mem ..),
      ((S.E.act u).map_perm g (i.mem ..)).trans (congrArg (perm g ·) (i.act u o m))⟩⟩

theorem hasLieCurves (h : ∀ (Z' : Flow) [Linear Z'] (q : Onto Z Z'), ∃ ι, HasNoDiffusionPart (S.curve q (Linear.lie Z')).energy ι) : HasLieCurves S.T :=
  ⟨fun q => ⟨_, S.isCurveOf q _ (h _ q).choose_spec, fun p => (S.good_curve q _ p).2⟩⟩

end Stage
end FiniteCoverTheory
