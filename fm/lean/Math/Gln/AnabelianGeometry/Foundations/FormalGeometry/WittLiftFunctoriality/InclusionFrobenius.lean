import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.InclusionExistence
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldModelInclusion

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel ModelInclusionExistence

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ)
  (Fs : Finset k)

theorem reduction_comp_red [Finite k] [CharP k p] (hq : q = Nat.card k) {K : Type} [Field K] [Algebra k K] (m : ℕ)
    (Fb : Polynomial (Polynomial k)) (y th : K)
    (rdA : LevelAdjoinRootRing om q (m + 1) Fs Fb →+* K) (hA : RdS om q Fs (m + 1) Fb rdA y th)
    (rdB : LevelAdjoinRootRing om q (m + 2) Fs Fb →+* K) (hB : RdS om q Fs (m + 2) Fb rdB y th)
    (red : LevelAdjoinRootRing om q (m + 2) Fs Fb →+* LevelAdjoinRootRing om q (m + 1) Fs Fb) (hred : RedSpec om q (m + 1) Fs Fb red) :
    rdA.comp red = rdB := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hc : (rdA.comp red).comp (algebraMap (WittLevelRing om q (m + 2)) _) = rdB.comp (algebraMap _ _) := by
    apply ModelInclusionHomEquality.hom_eq_Rk om hq (m + 2)
    intro a
    simp only [RingHom.comp_apply, hred.1, hB.2.2.1]
    have : TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) (m + 1)
        (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (m + 2)}) (tk om q a)) =
        Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (m + 1)}) (tk om q a) := rfl
    rw [this, hA.2.2.1]
  apply LiftedModelHomExt.wittLiftAlgebra_hom_ext
  · intro c; exact RingHom.congr_fun hc c
  · rw [RingHom.comp_apply, hred.2.1, hA.1, hB.1]
  · rw [RingHom.comp_apply, hred.2.2, hA.2.1, hB.2.1]

variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →+* L)

theorem liftInclusion_injective [CharP k p] (n : ℕ) (Fb Fbt : Polynomial (Polynomial k)) (y th : K) (tL : L)
    (rd : LevelAdjoinRootRing om q (n + 1) Fs Fb →+* K) (hrd : RdS om q Fs (n + 1) Fb rd y th)
    (rdt : LevelAdjoinRootRing om q (n + 1) Fs Fbt →+* L) (hrdt : RdS om q Fs (n + 1) Fbt rdt (j y) tL)
    (io : LevelAdjoinRootRing om q (n + 1) Fs Fb →ₐ[WittLevelRing om q (n + 1)] LevelAdjoinRootRing om q (n + 1) Fs Fbt)
    (hio : rdt.comp io.toRingHom = j.comp rd) : Function.Injective io := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  rw [injective_iff_map_eq_zero]
  intro a ha
  have key : ∀ i, i ≤ n + 1 → ∃ c, a = (p : LevelAdjoinRootRing om q (n + 1) Fs Fb) ^ i * c := by
    intro i
    induction i with
    | zero => intro _; exact ⟨a, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, hc⟩ := ih (by omega)
      have h1 : (p : LevelAdjoinRootRing om q (n + 1) Fs Fbt) ^ i * io c = 0 := by
        rw [← ha, hc, map_mul, map_pow, map_natCast]
      obtain ⟨d, hd⟩ := hrdt.2.2.2.2.2 i (io c) h1
      have h2 : rdt (io c) = 0 := by
        rw [hd, map_mul, map_pow, map_natCast, CharP.cast_eq_zero L p, zero_pow (by omega), zero_mul]
      have h3 : j (rd c) = 0 := by
        have := RingHom.congr_fun hio c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
        rw [← this, h2]
      rw [map_eq_zero] at h3
      obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp ((hrd.2.2.2.1 c).mp h3)
      exact ⟨c', by rw [hc, ← hc']; ring⟩
  obtain ⟨c, hc⟩ := key (n + 1) le_rfl
  rw [hc, GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero, zero_mul]

theorem isUnit_derivative_eval_of_reduction (m : ℕ) (Fb : Polynomial (Polynomial k)) (y th : K) (hMD : MDb k y Fs th Fb)
    (rd : LevelAdjoinRootRing om q m Fs Fb →+* K) (hrd : RdS om q Fs m Fb rd y th) :
    IsUnit (((LevelPolynomialLift om q m Fs Fb).map (AdjoinRoot.of _)).derivative.eval (levelAdjoinedRoot om q m Fs Fb)) := by
  obtain ⟨u, hu, hu1⟩ := hMD.2.2.2.2.2.2
  exact ModelInclusionFrobeniusLift.isUnit_derivative_eval_of_inverse om q m Fs Fb m (GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero om q m Fs Fb) rd y th hrd.2.2.1
    hrd.1 hrd.2.1 hrd.2.2.2.1 u (by rw [hrd.2.2.2.2.1]; exact hu) hu1

theorem inclusion_comm_frobeniusLift [Finite k] [CharP k p] (hq : q = Nat.card k) (n : ℕ) (Fb Fbt : Polynomial (Polynomial k))
    (y th : K) (tL : L) (hMD : MDb k y Fs th Fb)
    (rd : LevelAdjoinRootRing om q (n + 1) Fs Fb →+* K) (hrd : RdS om q Fs (n + 1) Fb rd y th)
    (rdt : LevelAdjoinRootRing om q (n + 1) Fs Fbt →+* L) (hrdt : RdS om q Fs (n + 1) Fbt rdt (j y) tL)
    (io : LevelAdjoinRootRing om q (n + 1) Fs Fb →ₐ[WittLevelRing om q (n + 1)] LevelAdjoinRootRing om q (n + 1) Fs Fbt)
    (hio : rdt.comp io.toRingHom = j.comp rd) (hof : ∀ a, io (AdjoinRoot.of _ a) = AdjoinRoot.of _ a)
    (si : LevelAdjoinRootRing om q (n + 1) Fs Fb →+* LevelAdjoinRootRing om q (n + 1) Fs Fb) (hsi : IsFrobeniusLift om q (n + 1) Fs Fb si)
    (si' : LevelAdjoinRootRing om q (n + 1) Fs Fbt →+* LevelAdjoinRootRing om q (n + 1) Fs Fbt) (hsi' : IsFrobeniusLift om q (n + 1) Fs Fbt si')
    (a : LevelAdjoinRootRing om q (n + 1) Fs Fb) : io (si a) = si' (io a) := by
  have hio' : ∀ x, rdt (io x) = j (rd x) := fun x => RingHom.congr_fun hio x
  have hyo : io (yk om q (n + 1) Fs Fb) = yk om q (n + 1) Fs Fbt := hof _
  have h := ModelInclusionFrobeniusLift.same_hom om q (n + 1) Fs Fb (n + 1) (GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero om q (n + 1) Fs Fbt)
    rdt hrdt.2.2.2.1 (io.toRingHom.comp si) (si'.comp io.toRingHom) (by
      apply LiftedModelHomExt.a0_hom_ext
      · intro c
        change io (si (algebraMap (WittLevelRing om q (n + 1)) _ c)) = si' (io (algebraMap (WittLevelRing om q (n + 1)) _ c))
        rw [hsi.1, AlgHom.commutes, hsi'.1]
      · change io (si (yk om q (n + 1) Fs Fb)) = si' (io (yk om q (n + 1) Fs Fb))
        rw [hsi.2.1, map_pow, hyo, hsi'.2.1]) (by
      change rdt (io (si _)) = rdt (si' (io _))
      rw [hio', ModelInclusionFrobeniusLift.reduction_frobeniusLift_eq_pow₂ om q (n + 1) Fs Fb hq rd y hrd.2.2.1 hrd.1 si hsi,
        ModelInclusionFrobeniusLift.reduction_frobeniusLift_eq_pow₂ om q (n + 1) Fs Fbt hq rdt (j y) hrdt.2.2.1 hrdt.1 si' hsi', hio', map_pow])
    (isUnit_derivative_eval_of_reduction om q Fs (n + 1) Fb y th hMD rd hrd)
  exact RingHom.congr_fun h a

theorem liftInclusion_liftedMvPolynomial_pow [Finite k] [CharP k p] (hq : q = Nat.card k) (n : ℕ) (Fb Fbt : Polynomial (Polynomial k))
    (y th : K) (tL : L)
    (rd : LevelAdjoinRootRing om q (n + 1) Fs Fb →+* K) (hrd : RdS om q Fs (n + 1) Fb rd y th)
    (rdt : LevelAdjoinRootRing om q (n + 1) Fs Fbt →+* L) (hrdt : RdS om q Fs (n + 1) Fbt rdt (j y) tL)
    (io : LevelAdjoinRootRing om q (n + 1) Fs Fb →ₐ[WittLevelRing om q (n + 1)] LevelAdjoinRootRing om q (n + 1) Fs Fbt)
    (hio : rdt.comp io.toRingHom = j.comp rd) (P P' : MvPolynomial (Fin 3) k)
    (hP : j (MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] P) =
      MvPolynomial.aeval ![j y, (LinearFactorProduct₃ (j y) Fs)⁻¹, tL] P') :
    io (hk om q (n + 1) Fs Fb P ^ (q ^ (n + 1 - 1))) = hk om q (n + 1) Fs Fbt P' ^ (q ^ (n + 1 - 1)) := by
  classical
  have hio' : ∀ x, rdt (io x) = j (rd x) := fun x => RingHom.congr_fun hio x
  have h1 : rdt (io (hk om q (n + 1) Fs Fb P) - hk om q (n + 1) Fs Fbt P') = 0 := by
    rw [map_sub, hio', LiftedModelHomExt.map_liftedMvPolynomial_eq_aeval om q (n + 1) Fs Fb rd y th hrd.2.2.1 hrd.1 hrd.2.1,
      LiftedModelHomExt.map_liftedMvPolynomial_eq_aeval om q (n + 1) Fs Fbt rdt (j y) tL hrdt.2.2.1 hrdt.1 hrdt.2.1, hP, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((hrdt.2.2.2.1 _).mp h1)
  obtain ⟨d, hd⟩ := PowerCongruence.power_congruence_holds _ p (Fact.out) _ _ ⟨c, by rw [← hc, mul_comm]⟩ (n + 1) (by omega)
  rw [GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero, zero_mul, sub_eq_zero] at hd
  let _ := Fintype.ofFinite k
  obtain ⟨f, -, hcard⟩ := FiniteField.card k p
  have hpq : p ∣ q := by
    rw [hq, ← Fintype.card_eq_nat_card, hcard]
    exact dvd_pow_self p (PNat.ne_zero f)
  obtain ⟨r, hr⟩ := pow_dvd_pow_of_dvd hpq n
  rw [map_pow, Nat.add_sub_cancel, hr, pow_mul, pow_mul]
  rw [Nat.add_sub_cancel] at hd
  rw [hd]

end FunctionFieldModelInclusion
end G
end PadicSections
