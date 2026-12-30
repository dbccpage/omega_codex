import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.Part01
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Monic
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit

noncomputable section

namespace PadicSections
namespace G
namespace ActExB

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k))
  (rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K)

theorem reduction_of_algebraMap_eq_eval (y : K) (hy : rd (yk om q (κ + 1) Fs Fb) = y) (P : (WittLevelRing om q (κ + 1))[X]) :
    rd (AdjoinRoot.of _ (algebraMap _ (A0k om q (κ + 1) Fs) P)) =
      P.eval₂ (rd.comp (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb))) y := by
  have h : (rd.comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb))).comp
      (algebraMap _ (A0k om q (κ + 1) Fs)) =
      eval₂RingHom (rd.comp (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb))) y := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      rfl
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      exact hy
  exact RingHom.congr_fun h P

theorem reduction_liftP_eq_aeval (y : K) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a) (c : k[X]) :
    rd (AdjoinRoot.of _ (algebraMap _ (A0k om q (κ + 1) Fs) (coefficientwiseWittLift om q (κ + 1) c))) =
      aeval y c := by
  rw [reduction_of_algebraMap_eq_eval om q κ Fs Fb rd y hy]
  unfold coefficientwiseWittLift
  rw [Polynomial.sum_def, eval₂_finsetSum, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [eval₂_monomial, RingHom.comp_apply, ht]

theorem map_lift_reduction_eq_map_aeval (y : K) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a) :
    (LevelPolynomialLift om q (κ + 1) Fs Fb).map (rd.comp (AdjoinRoot.of _)) = Fb.map (aeval y).toRingHom := by
  ext m
  have hc := TeichmullerLiftMonic.sum_mono_coeff Fb
    (fun c => algebraMap (WittLevelRing om q (κ + 1))[X] (A0k om q (κ + 1) Fs) (coefficientwiseWittLift om q (κ + 1) c))
    (by simp [coefficientwiseWittLift]) m
  rw [coeff_map, coeff_map, show (LevelPolynomialLift om q (κ + 1) Fs Fb).coeff m = _ from hc, RingHom.comp_apply,
    reduction_liftP_eq_aeval om q κ Fs Fb rd y hy ht]
  rfl

theorem reduction_aeval_eq_eval_map (y : K) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a) (x : LevelAdjoinRootRing om q (κ + 1) Fs Fb) :
    rd (aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb)) = (Fb.map (aeval y).toRingHom).eval (rd x) := by
  rw [aeval_def, AdjoinRoot.algebraMap_eq, Polynomial.hom_eval₂, ← eval_map,
    map_lift_reduction_eq_map_aeval om q κ Fs Fb rd y hy ht]

theorem reduction_aeval_derivative_eq_eval (y : K) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a) (x : LevelAdjoinRootRing om q (κ + 1) Fs Fb) :
    rd (aeval x (derivative (LevelPolynomialLift om q (κ + 1) Fs Fb))) =
      (derivative (Fb.map (aeval y).toRingHom)).eval (rd x) := by
  rw [aeval_def, AdjoinRoot.algebraMap_eq, Polynomial.hom_eval₂, ← eval_map,
    ← derivative_map, map_lift_reduction_eq_map_aeval om q κ Fs Fb rd y hy ht]

theorem p_nil : IsNilpotent (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb) := by
  refine ⟨κ + 1, ?_⟩
  rw [← map_natCast (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb)), ← map_pow,
    ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (κ + 1)})), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]

variable {om q κ Fs Fb rd}

theorem isNilpotent_sub_of_reduction_eq (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (a b : LevelAdjoinRootRing om q (κ + 1) Fs Fb) (h : rd a = rd b) : IsNilpotent (a - b) := by
  have hm : a - b ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)} :=
    (hker _).1 (by rw [map_sub, h, sub_self])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
  rw [← hc]
  exact (Commute.all c _).isNilpotent_mul_left (p_nil om q κ Fs Fb)

theorem isUnit_of_reduction_mul_eq_one (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (a w : LevelAdjoinRootRing om q (κ + 1) Fs Fb) (h : rd w * rd a = 1) : IsUnit a := by
  have hn : IsNilpotent (w * a - 1) := isNilpotent_sub_of_reduction_eq hker _ _ (by rw [map_mul, h, map_one])
  have hu : IsUnit (w * a) := by
    have := hn.isUnit_add_one
    rwa [sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_right hu

end ActExB
end G
end PadicSections
