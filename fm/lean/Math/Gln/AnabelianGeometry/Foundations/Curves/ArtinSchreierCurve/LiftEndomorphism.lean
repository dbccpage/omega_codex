import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Defs

noncomputable section

namespace PadicSections
namespace G
open Polynomial

variable {K : Type} [Field K] {p : ℕ} {f : K[X]}

theorem artinSchreierLiftEnd_ratExt {M : Type} [CommRing M] (u v : RatFunc K →+* M)
    (hC : ∀ c, u (algebraMap K (RatFunc K) c) = v (algebraMap K (RatFunc K) c))
    (hX : u RatFunc.X = v RatFunc.X) : u = v := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  apply Polynomial.ringHom_ext
  · intro c; simp only [RingHom.comp_apply, RatFunc.algebraMap_C]; exact hC c
  · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]; exact hX

theorem artinSchreierLiftEnd_ext {M : Type} [CommRing M] (u v : AdjoinRoot (artinSchreierRatFuncPoly K p f) →+* M)
    (h1 : ∀ r, u (AdjoinRoot.of _ r) = v (AdjoinRoot.of _ r))
    (h2 : u (artinSchreierY K p f) = v (artinSchreierY K p f)) : u = v := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro c; exact h1 c
  · exact h2

theorem artinSchreierLiftEnd_eval (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierRatFuncPoly K p f)) :
    (artinSchreierRatFuncPoly K p f).eval₂ ((AdjoinRoot.of _).comp α) w =
      w ^ p - w - AdjoinRoot.of _ (α (algebraMap K[X] (RatFunc K) f)) := by
  have key : ∀ (i : RatFunc K →+* AdjoinRoot (artinSchreierRatFuncPoly K p f)) (w : AdjoinRoot (artinSchreierRatFuncPoly K p f)) (a : RatFunc K),
      (X ^ p - X - C a).eval₂ i w = w ^ p - w - i a := by
    intro i w a; rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  exact key _ w _

def artinSchreierLiftEnd (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierRatFuncPoly K p f))
    (h : w ^ p - w = AdjoinRoot.of _ (α (algebraMap K[X] (RatFunc K) f))) :
    AdjoinRoot (artinSchreierRatFuncPoly K p f) →+* AdjoinRoot (artinSchreierRatFuncPoly K p f) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp α) w (by rw [artinSchreierLiftEnd_eval, h, sub_self])

theorem artinSchreierLiftEnd_of (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierRatFuncPoly K p f)) (h) (r : RatFunc K) :
    artinSchreierLiftEnd α w h (AdjoinRoot.of _ r) = AdjoinRoot.of _ (α r) := by
  unfold artinSchreierLiftEnd; rw [AdjoinRoot.lift_of]; rfl

theorem artinSchreierLiftEnd_y (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierRatFuncPoly K p f)) (h) :
    artinSchreierLiftEnd α w h (artinSchreierY K p f) = w := by
  unfold artinSchreierLiftEnd artinSchreierY; rw [AdjoinRoot.lift_root]

theorem artinSchreierLiftEnd_C (c : K) :
    algebraMap K (RatFunc K) c = algebraMap K[X] (RatFunc K) (C c) := by
  rw [RatFunc.algebraMap_C]; rfl

def ratFuncCoeffMap (g : K →+* K) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A := K[X]) (g := (algebraMap K[X] (RatFunc K)).comp (mapRingHom g))
    ((IsFractionRing.injective K[X] (RatFunc K)).comp (Polynomial.map_injective g g.injective))

theorem ratFuncCoeffMap_alg (g : K →+* K) (q : K[X]) :
    ratFuncCoeffMap g (algebraMap K[X] (RatFunc K) q) = algebraMap K[X] (RatFunc K) (q.map g) := by
  unfold ratFuncCoeffMap; rw [IsFractionRing.lift_algebraMap]; rfl

theorem ratFuncCoeffMap_C (g : K →+* K) (c : K) :
    ratFuncCoeffMap g (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) (g c) := by
  rw [artinSchreierLiftEnd_C, ratFuncCoeffMap_alg, map_C, artinSchreierLiftEnd_C]

theorem ratFuncCoeffMap_X (g : K →+* K) : ratFuncCoeffMap g RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncCoeffMap_alg, map_X]

theorem ratFuncCoeffMap_comp (g h : K →+* K) : ratFuncCoeffMap (g.comp h) = (ratFuncCoeffMap g).comp (ratFuncCoeffMap h) :=
  artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.comp_apply, ratFuncCoeffMap_C])
    (by simp only [RingHom.comp_apply, ratFuncCoeffMap_X])

theorem ratFuncCoeffMap_id : ratFuncCoeffMap (RingHom.id K) = RingHom.id _ :=
  artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.id_apply, ratFuncCoeffMap_C])
    (by simp only [RingHom.id_apply, ratFuncCoeffMap_X])

theorem ratFuncScaleX_inj (ζ : K) (hζ : ζ ≠ 0) : Function.Injective (compRingHom (C ζ * X : K[X])) := by
  intro u v huv
  have e : (C ζ * X : K[X]).comp (C ζ⁻¹ * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hζ, C_1, one_mul]
  have := congrArg (fun q => q.comp (C ζ⁻¹ * X)) huv
  simp only [coe_compRingHom_apply, comp_assoc, e, comp_X] at this
  exact this

def ratFuncScaleX (ζ : K) (hζ : ζ ≠ 0) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A := K[X]) (g := (algebraMap K[X] (RatFunc K)).comp (compRingHom (C ζ * X)))
    ((IsFractionRing.injective K[X] (RatFunc K)).comp (ratFuncScaleX_inj ζ hζ))

theorem ratFuncScaleX_alg (ζ : K) (hζ : ζ ≠ 0) (q : K[X]) :
    ratFuncScaleX ζ hζ (algebraMap K[X] (RatFunc K) q) = algebraMap K[X] (RatFunc K) (q.comp (C ζ * X)) := by
  unfold ratFuncScaleX; rw [IsFractionRing.lift_algebraMap]; rfl

theorem ratFuncScaleX_C (ζ : K) (hζ : ζ ≠ 0) (c : K) :
    ratFuncScaleX ζ hζ (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) c := by
  rw [artinSchreierLiftEnd_C, ratFuncScaleX_alg, C_comp]

theorem ratFuncScaleX_X (ζ : K) (hζ : ζ ≠ 0) :
    ratFuncScaleX ζ hζ RatFunc.X = algebraMap K (RatFunc K) ζ * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncScaleX_alg, X_comp, map_mul, artinSchreierLiftEnd_C]

end G
end PadicSections
