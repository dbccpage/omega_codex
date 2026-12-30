import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CubicCover.GenusOne

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveC

open B ExG1CurveA ExG1CurveB Polynomial

variable {k : Type} [Field k]

theorem eval_root_Pc_eq_zero_of_fix_fx (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) :
    eval₂ ((AdjoinRoot.of (CubicCoverPolynomial k)).comp τ.toRingHom) (AdjoinRoot.root (CubicCoverPolynomial k)) (CubicCoverPolynomial k) = 0 := by
  show eval₂ ((AdjoinRoot.of (CubicCoverPolynomial k)).comp τ.toRingHom) (AdjoinRoot.root (CubicCoverPolynomial k)) (X ^ 3 - C (fx k)) = 0
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, hτ, ← AdjoinRoot.algebraMap_eq, root_cube, sub_self]

def cubicCoverLift (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) : Lc k →+* Lc k :=
  AdjoinRoot.lift ((AdjoinRoot.of (CubicCoverPolynomial k)).comp τ.toRingHom) (AdjoinRoot.root (CubicCoverPolynomial k)) (eval_root_Pc_eq_zero_of_fix_fx τ hτ)

theorem cubicCoverLift_mk (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) (q : Polynomial (RatFunc k)) :
    cubicCoverLift τ hτ (AdjoinRoot.mk (CubicCoverPolynomial k) q) = AdjoinRoot.mk (CubicCoverPolynomial k) (q.map τ.toRingHom) := by
  rw [cubicCoverLift, AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map,
    AdjoinRoot.algebraMap_eq]

theorem cubicCoverLift_of (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) (r : RatFunc k) :
    cubicCoverLift τ hτ (AdjoinRoot.of (CubicCoverPolynomial k) r) = AdjoinRoot.of (CubicCoverPolynomial k) (τ r) := by
  rw [cubicCoverLift, AdjoinRoot.lift_of]
  rfl

theorem symm_apply_branchFunction (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) : τ.symm (fx k) = fx k := by
  rw [RingEquiv.symm_apply_eq, hτ]

theorem cubicCoverLift_symm_apply_lift (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) (x : Lc k) :
    cubicCoverLift τ.symm (symm_apply_branchFunction τ hτ) (cubicCoverLift τ hτ x) = x := by
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [cubicCoverLift_mk, cubicCoverLift_mk, Polynomial.map_map]
    have e : (τ.symm.toRingHom).comp τ.toRingHom = RingHom.id _ := by
      ext r
      simp
    rw [e, Polynomial.map_id]

def eT (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) : Lc k ≃+* Lc k :=
  RingEquiv.ofRingHom (cubicCoverLift τ hτ) (cubicCoverLift τ.symm (symm_apply_branchFunction τ hτ))
    (RingHom.ext fun x => by
      have := cubicCoverLift_symm_apply_lift τ.symm (symm_apply_branchFunction τ hτ) x
      simpa using this)
    (RingHom.ext fun x => cubicCoverLift_symm_apply_lift τ hτ x)

theorem eT_mk (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) (q : Polynomial (RatFunc k)) :
    eT τ hτ (AdjoinRoot.mk (CubicCoverPolynomial k) q) = AdjoinRoot.mk (CubicCoverPolynomial k) (q.map τ.toRingHom) :=
  cubicCoverLift_mk τ hτ q

theorem eT_of (τ : RatFunc k ≃+* RatFunc k) (hτ : τ (fx k) = fx k) (r : RatFunc k) :
    eT τ hτ (AdjoinRoot.of (CubicCoverPolynomial k) r) = AdjoinRoot.of (CubicCoverPolynomial k) (τ r) :=
  cubicCoverLift_of τ hτ r

end ExG1CurveC
end G
end PadicSections
