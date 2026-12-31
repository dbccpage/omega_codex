import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.DerivativeUnit
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.IntegralElements
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Reduction
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.FrobeniusLiftPower

noncomputable section

namespace PadicSections
namespace G
namespace ModelInclusionExistence

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ)
  (Fs : Finset k)

def RdS {K : Type} [Field K] [Algebra k K] (m : ℕ) (Fb : Polynomial (Polynomial k))
    (rd : LevelAdjoinRootRing om q m Fs Fb →+* K) (y th : K) : Prop :=
  rd (yk om q m Fs Fb) = y ∧ rd (levelAdjoinedRoot om q m Fs Fb) = th ∧
    (∀ a : k, rd (algebraMap (WittLevelRing om q m) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k K a) ∧
    (∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q m Fs Fb)}) ∧
    Set.range rd = (Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) ∧
    ∀ (i : ℕ) (a : LevelAdjoinRootRing om q m Fs Fb), (p : LevelAdjoinRootRing om q m Fs Fb) ^ i * a = 0 →
      ∃ c, a = (p : LevelAdjoinRootRing om q m Fs Fb) ^ (m - i) * c

variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →+* L)
  (hj : ∀ a : k, j (algebraMap k K a) = algebraMap k L a)
include hj

theorem j_aeval (y : K) : j.comp (aeval (R := k) y).toRingHom = (aeval (R := k) (j y)).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a; simp [hj]
  · simp

theorem map_Ey (y : K) : j (LinearFactorProduct₃ y Fs) = LinearFactorProduct₃ (j y) Fs := by
  simp [LinearFactorProduct₃, map_prod, hj]

theorem j_adjoin (y th : K) (tL : L)
    (hth : j th ∈ Algebra.adjoin k ({j y, (LinearFactorProduct₃ (j y) Fs)⁻¹, tL} : Set L)) :
    ∀ x ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K),
      j x ∈ Algebra.adjoin k ({j y, (LinearFactorProduct₃ (j y) Fs)⁻¹, tL} : Set L) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact Algebra.subset_adjoin (by simp)
    · rw [map_inv₀, map_Ey Fs j hj]; exact Algebra.subset_adjoin (by simp)
    · exact hth
  | algebraMap r => rw [hj]; exact Subalgebra.algebraMap_mem _ r
  | add x1 x2 _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul x1 x2 _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

theorem rk_eq [Finite k] [CharP k p] (hq : q = Nat.card k) (m : ℕ) (Fb Fbt : Polynomial (Polynomial k))
    (rd : LevelAdjoinRootRing om q m Fs Fb →+* K) (rdt : LevelAdjoinRootRing om q m Fs Fbt →+* L)
    (hc : ∀ a : k, rd (algebraMap (WittLevelRing om q m) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k K a)
    (hct : ∀ a : k, rdt (algebraMap (WittLevelRing om q m) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k L a)
    (c : WittLevelRing om q m) : rdt (algebraMap (WittLevelRing om q m) _ c) = j (rd (algebraMap (WittLevelRing om q m) _ c)) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have h := ModelInclusionHomEquality.hom_eq_Rk om hq m (rdt.comp (algebraMap (WittLevelRing om q m) _))
    (j.comp (rd.comp (algebraMap (WittLevelRing om q m) _))) (fun a => by
      simp only [RingHom.comp_apply, hc, hct, hj])
  exact RingHom.congr_fun h c

theorem exists_modelInclusion_comp_reduction [Finite k] [CharP k p] (hq : q = Nat.card k) (n : ℕ) (Fb Fbt : Polynomial (Polynomial k))
    (y th : K) (tL : L) (hMD : MDb k y Fs th Fb)
    (rd : LevelAdjoinRootRing om q (n + 1) Fs Fb →+* K) (hrd : RdS om q Fs (n + 1) Fb rd y th)
    (rdt : LevelAdjoinRootRing om q (n + 1) Fs Fbt →+* L) (hrdt : RdS om q Fs (n + 1) Fbt rdt (j y) tL)
    (hth : j th ∈ Algebra.adjoin k ({j y, (LinearFactorProduct₃ (j y) Fs)⁻¹, tL} : Set L)) :
    ∃ io : LevelAdjoinRootRing om q (n + 1) Fs Fb →ₐ[WittLevelRing om q (n + 1)] LevelAdjoinRootRing om q (n + 1) Fs Fbt,
      rdt.comp io.toRingHom = j.comp rd ∧
      ∀ a, io (AdjoinRoot.of _ a) = AdjoinRoot.of _ a := by
  have hpN : (p : LevelAdjoinRootRing om q (n + 1) Fs Fbt) ^ (n + 1) = 0 := GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero om q (n + 1) Fs Fbt
  set F := (LevelPolynomialLift om q (n + 1) Fs Fb).map (algebraMap (A0k om q (n + 1) Fs) (LevelAdjoinRootRing om q (n + 1) Fs Fbt))
  have hmap : (LevelPolynomialLift om q (n + 1) Fs Fb).map (rdt.comp (algebraMap (A0k om q (n + 1) Fs) _)) =
      Fb.map (aeval (j y)).toRingHom :=
    ModelInclusionFrobeniusLift.map_liftedPolynomial om q (n + 1) Fs Fb _ (j y) (fun a => hrdt.2.2.1 a) hrdt.1
  have hev : ∀ x, rdt (F.eval x) = (Fb.map (aeval (j y)).toRingHom).eval (rdt x) := by
    intro x
    rw [eval_map, Polynomial.hom_eval₂, ← eval_map, hmap]
  have hevd : ∀ x, rdt (F.derivative.eval x) =
      (Fb.derivative.map (aeval (j y)).toRingHom).eval (rdt x) := by
    intro x
    rw [derivative_map, eval_map, Polynomial.hom_eval₂, ← eval_map, ← derivative_map, hmap,
      derivative_map]
  have hjm : ∀ G : Polynomial (Polynomial k), (G.map (aeval (j y)).toRingHom).eval (j th) =
      j ((G.map (aeval y).toRingHom).eval th) := by
    intro G
    rw [← j_aeval j hj y, ← Polynomial.map_map, eval_map, eval_map, Polynomial.hom_eval₂, eval₂_map]
  have hr : j th ∈ Set.range rdt := by rw [hrdt.2.2.2.2.1]; exact hth
  obtain ⟨a0, ha0⟩ := hr
  obtain ⟨u, hu, hu1⟩ := hMD.2.2.2.2.2.2
  have hur : j u ∈ Set.range rdt := by
    rw [hrdt.2.2.2.2.1]; exact j_adjoin Fs j hj y th tL hth u hu
  obtain ⟨v, hv⟩ := hur
  obtain ⟨t, ht0, ht1, -⟩ := ModelInclusionRootLifting.root_ex p (n + 1) hpN rdt hrdt.2.2.2.1 F a0
    (by rw [hev, ha0, hjm, hMD.2.2.2.2.2.1, map_zero]) v
    (by rw [hevd, ha0, hjm, hv, ← map_mul, hu1, map_one])
  have hroot : (LevelPolynomialLift om q (n + 1) Fs Fb).eval₂
      (IsScalarTower.toAlgHom (WittLevelRing om q (n + 1)) (A0k om q (n + 1) Fs) (LevelAdjoinRootRing om q (n + 1) Fs Fbt)) t = 0 := by
    rw [← ht0, eval_map]; rfl
  refine ⟨AdjoinRoot.liftAlgHom _ _ t hroot, ?_, fun a => by simp⟩
  apply LiftedModelHomExt.wittLiftAlgebra_hom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact rk_eq om q Fs j hj hq (n + 1) Fb Fbt rd rdt hrd.2.2.1 hrdt.2.2.1 c
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hrd.1]
    have : AdjoinRoot.liftAlgHom (LevelPolynomialLift om q (n + 1) Fs Fb) _ t hroot (yk om q (n + 1) Fs Fb) =
        yk om q (n + 1) Fs Fbt := by simp [yk]
    rw [this, hrdt.1]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hrd.2.1]
    have : AdjoinRoot.liftAlgHom (LevelPolynomialLift om q (n + 1) Fs Fb) _ t hroot (levelAdjoinedRoot om q (n + 1) Fs Fb) = t := by
      simp [levelAdjoinedRoot]
    rw [this, ht1, ha0]

end ModelInclusionExistence
end G
end PadicSections
