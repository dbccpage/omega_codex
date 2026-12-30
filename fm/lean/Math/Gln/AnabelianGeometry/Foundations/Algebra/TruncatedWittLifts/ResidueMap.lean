import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Monic

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittResidueMap

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel IntermediateField

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [CharP k p] [Field K] [Algebra k K]
  (om : TeichmullerMapData k p) (q : ℕ) (π : TeichmullerWittSubring k om q →+* k) (κ : ℕ)

def piK : WittLevelRing om q (κ + 1) →+* k :=
  Ideal.Quotient.lift _ π (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero κ), mul_zero])

theorem wittResidueMap_mk (w : ConstructionWittRing om q) : piK om q π κ (Ideal.Quotient.mk _ w) = π w :=
  Ideal.Quotient.lift_mk _ _ _

variable (y : K)

def rX : (WittLevelRing om q (κ + 1))[X] →+* k⟮y⟯ :=
  eval₂RingHom ((algebraMap k k⟮y⟯).comp (piK om q π κ)) (AdjoinSimple.gen k y)

theorem algebraMap_rX_eq_eval (P : (WittLevelRing om q (κ + 1))[X]) :
    algebraMap k⟮y⟯ K (rX om q π κ y P) = P.eval₂ ((algebraMap k K).comp (piK om q π κ)) y := by
  unfold rX
  rw [coe_eval₂RingHom, hom_eval₂, AdjoinSimple.algebraMap_gen, ← RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq]

variable (Fs : Finset k)

theorem isUnit_rX_X_mul_prod (hT : Transcendental k y) :
    IsUnit (rX om q π κ y (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a))) := by
  refine isUnit_iff_ne_zero.mpr (fun h => ?_)
  have h2 := congrArg (algebraMap k⟮y⟯ K) h
  rw [algebraMap_rX_eq_eval, map_zero, eval₂_mul, eval₂_X, eval₂_finsetProd] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hT (h3 ▸ isAlgebraic_zero)
  · rw [Finset.prod_eq_zero_iff] at h3
    obtain ⟨a, -, h4⟩ := h3
    rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h4
    exact hT (h4 ▸ isAlgebraic_algebraMap _)

def rd0 (hT : Transcendental k y) : A0k om q (κ + 1) Fs →+* k⟮y⟯ :=
  IsLocalization.Away.lift _ (g := rX om q π κ y) (isUnit_rX_X_mul_prod om q π κ y Fs hT)

theorem baseReduction_algebraMap (hT : Transcendental k y) (P : (WittLevelRing om q (κ + 1))[X]) :
    rd0 om q π κ y Fs hT (algebraMap _ _ P) = rX om q π κ y P := by
  unfold rd0
  rw [IsLocalization.Away.lift_eq]

theorem algebraMap_rX_liftP_eq_aeval (hπ1 : ∀ a, π (tk om q a) = a) (c : k[X]) :
    algebraMap k⟮y⟯ K (rX om q π κ y (coefficientwiseWittLift om q (κ + 1) c)) = aeval y c := by
  rw [algebraMap_rX_eq_eval]
  unfold coefficientwiseWittLift
  rw [Polynomial.sum_def, eval₂_finsetSum, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [eval₂_monomial, RingHom.comp_apply, wittResidueMap_mk, hπ1]

variable (th : K) (Fb : Polynomial (Polynomial k))

theorem map_Fk_rd0_eq_map_aeval (hT : Transcendental k y) (hπ1 : ∀ a, π (tk om q a) = a) :
    (LevelPolynomialLift om q (κ + 1) Fs Fb).map ((algebraMap k⟮y⟯ K).comp (rd0 om q π κ y Fs hT)) =
      Fb.map (aeval y).toRingHom := by
  ext m
  have hc := TeichmullerLiftMonic.sum_mono_coeff Fb
    (fun c => algebraMap (WittLevelRing om q (κ + 1))[X] (A0k om q (κ + 1) Fs) (coefficientwiseWittLift om q (κ + 1) c))
    (by simp [coefficientwiseWittLift]) m
  rw [coeff_map, coeff_map, show (LevelPolynomialLift om q (κ + 1) Fs Fb).coeff m = _ from hc, RingHom.comp_apply,
    baseReduction_algebraMap, algebraMap_rX_liftP_eq_aeval om q π κ y hπ1]
  rfl

def rd (hT : Transcendental k y) (hπ1 : ∀ a, π (tk om q a) = a)
    (hF : (Fb.map (aeval y).toRingHom).eval th = 0) : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K :=
  AdjoinRoot.lift ((algebraMap k⟮y⟯ K).comp (rd0 om q π κ y Fs hT)) th (by
    rw [← eval_map, map_Fk_rd0_eq_map_aeval om q π κ y Fs Fb hT hπ1]
    exact hF)

variable (hT : Transcendental k y) (hπ1 : ∀ a, π (tk om q a) = a)
  (hF : (Fb.map (aeval y).toRingHom).eval th = 0)

theorem rd_yk_eq : rd om q π κ y Fs th Fb hT hπ1 hF (yk om q (κ + 1) Fs Fb) = y := by
  unfold rd yk
  rw [AdjoinRoot.lift_of, RingHom.comp_apply, baseReduction_algebraMap]
  unfold rX
  rw [coe_eval₂RingHom, eval₂_X, AdjoinSimple.algebraMap_gen]

theorem rd_thk_eq : rd om q π κ y Fs th Fb hT hπ1 hF (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th := by
  unfold rd levelAdjoinedRoot
  rw [AdjoinRoot.lift_root]

theorem rd_algebraMap_eq_piK (c : WittLevelRing om q (κ + 1)) :
    rd om q π κ y Fs th Fb hT hπ1 hF (algebraMap (WittLevelRing om q (κ + 1)) _ c) =
      algebraMap k K (piK om q π κ c) := by
  unfold rd
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, AdjoinRoot.lift_of, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply (WittLevelRing om q (κ + 1)) (WittLevelRing om q (κ + 1))[X] (A0k om q (κ + 1) Fs),
    baseReduction_algebraMap, show algebraMap (WittLevelRing om q (κ + 1)) (WittLevelRing om q (κ + 1))[X] c = C c from rfl]
  unfold rX
  rw [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]

theorem rd_algebraMap_tk_eq (a : k) :
    rd om q π κ y Fs th Fb hT hπ1 hF
      (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k K a := by
  rw [rd_algebraMap_eq_piK, wittResidueMap_mk, hπ1]

end TruncatedWittResidueMap
end G
end PadicSections
