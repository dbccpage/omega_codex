import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.InclusionFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace ModelInclusionReduction

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel ModelInclusionExistence

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ)
  (Fs : Finset k)
variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →+* L)

theorem liftInclusion_comm_transition [Finite k] [CharP k p] (hq : q = Nat.card k) (n : ℕ) (Fb Fbt : Polynomial (Polynomial k))
    (y th : K) (tL : L) (hMD : MDb k y Fs th Fb)
    (rd1 : LevelAdjoinRootRing om q (n + 1) Fs Fb →+* K) (hrd1 : RdS om q Fs (n + 1) Fb rd1 y th)
    (rd2 : LevelAdjoinRootRing om q (n + 2) Fs Fb →+* K) (hrd2 : RdS om q Fs (n + 2) Fb rd2 y th)
    (rdt1 : LevelAdjoinRootRing om q (n + 1) Fs Fbt →+* L) (hrdt1 : RdS om q Fs (n + 1) Fbt rdt1 (j y) tL)
    (rdt2 : LevelAdjoinRootRing om q (n + 2) Fs Fbt →+* L) (hrdt2 : RdS om q Fs (n + 2) Fbt rdt2 (j y) tL)
    (io1 : LevelAdjoinRootRing om q (n + 1) Fs Fb →ₐ[WittLevelRing om q (n + 1)] LevelAdjoinRootRing om q (n + 1) Fs Fbt)
    (hio1 : rdt1.comp io1.toRingHom = j.comp rd1) (hof1 : ∀ a, io1 (AdjoinRoot.of _ a) = AdjoinRoot.of _ a)
    (io2 : LevelAdjoinRootRing om q (n + 2) Fs Fb →ₐ[WittLevelRing om q (n + 2)] LevelAdjoinRootRing om q (n + 2) Fs Fbt)
    (hio2 : rdt2.comp io2.toRingHom = j.comp rd2) (hof2 : ∀ a, io2 (AdjoinRoot.of _ a) = AdjoinRoot.of _ a)
    (red : LevelAdjoinRootRing om q (n + 2) Fs Fb →+* LevelAdjoinRootRing om q (n + 1) Fs Fb) (hred : RedSpec om q (n + 1) Fs Fb red)
    (red' : LevelAdjoinRootRing om q (n + 2) Fs Fbt →+* LevelAdjoinRootRing om q (n + 1) Fs Fbt) (hred' : RedSpec om q (n + 1) Fs Fbt red')
    (a : LevelAdjoinRootRing om q (n + 2) Fs Fb) : red' (io2 a) = io1 (red a) := by
  have h := ModelInclusionFrobeniusLift.same_hom om q (n + 2) Fs Fb (n + 1) (GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero om q (n + 1) Fs Fbt)
    rdt1 hrdt1.2.2.2.1 (red'.comp io2.toRingHom) (io1.toRingHom.comp red) (by
      apply LiftedModelHomExt.a0_hom_ext
      · intro c
        change red' (io2 (algebraMap (WittLevelRing om q (n + 2)) _ c)) = io1 (red (algebraMap (WittLevelRing om q (n + 2)) _ c))
        rw [AlgHom.commutes, hred'.1, hred.1, AlgHom.commutes]
      · change red' (io2 (yk om q (n + 2) Fs Fb)) = io1 (red (yk om q (n + 2) Fs Fb))
        rw [hred.2.1]
        have e2 : io2 (yk om q (n + 2) Fs Fb) = yk om q (n + 2) Fs Fbt := hof2 _
        have e1 : io1 (yk om q (n + 1) Fs Fb) = yk om q (n + 1) Fs Fbt := hof1 _
        rw [e2, e1, hred'.2.1]) (by
      change rdt1 (red' (io2 _)) = rdt1 (io1 (red _))
      have e := RingHom.congr_fun (FunctionFieldModelInclusion.reduction_comp_red om q Fs hq n Fbt (j y) tL rdt1 hrdt1 rdt2 hrdt2 red' hred')
        (io2 (levelAdjoinedRoot om q (n + 2) Fs Fb))
      rw [RingHom.comp_apply] at e
      have f2 := RingHom.congr_fun hio2 (levelAdjoinedRoot om q (n + 2) Fs Fb)
      have f1 := RingHom.congr_fun hio1 (levelAdjoinedRoot om q (n + 1) Fs Fb)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at f1 f2
      rw [e, hred.2.2, f2, f1, hrd1.2.1, hrd2.2.1])
    (FunctionFieldModelInclusion.isUnit_derivative_eval_of_reduction om q Fs (n + 2) Fb y th hMD rd2 hrd2)
  exact RingHom.congr_fun h a

end ModelInclusionReduction
end G
end PadicSections
