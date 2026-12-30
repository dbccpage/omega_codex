import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.LiftEndomorphism

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

theorem transcendental_const_div_X (a : K) (ha : a ≠ 0) :
    Transcendental K (algebraMap K (RatFunc K) a / RatFunc.X) := by
  rintro ⟨q, hq0, hq⟩
  apply RatFunc.transcendental_X (K := K)
  rw [← IsAlgebraic.inv_iff]
  refine ⟨q.comp (C a * X), fun h => hq0 (ratFuncScaleX_inj a ha (by
    simp only [coe_compRingHom_apply, zero_comp]; exact h)), ?_⟩
  rw [aeval_comp, map_mul, aeval_C, aeval_X, ← div_eq_mul_inv]
  exact hq

def ratFuncInversionHom (a : K) (ha : a ≠ 0) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A := K[X])
    (g := (aeval (algebraMap K (RatFunc K) a / RatFunc.X)).toRingHom)
    ((transcendental_iff_injective).1 (transcendental_const_div_X a ha))

theorem ratFuncInversionHom_alg (a : K) (ha : a ≠ 0) (q : K[X]) :
    ratFuncInversionHom a ha (algebraMap K[X] (RatFunc K) q) = aeval (algebraMap K (RatFunc K) a / RatFunc.X) q := by
  unfold ratFuncInversionHom; rw [IsFractionRing.lift_algebraMap]; rfl

theorem ratFuncInversionHom_C (a : K) (ha : a ≠ 0) (c : K) :
    ratFuncInversionHom a ha (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) c := by
  have h := ratFuncInversionHom_alg a ha (C c)
  rw [aeval_C, ← artinSchreierLiftEnd_C] at h
  exact h

theorem ratFuncInversionHom_X (a : K) (ha : a ≠ 0) :
    ratFuncInversionHom a ha RatFunc.X = algebraMap K (RatFunc K) a / RatFunc.X := by
  have h := ratFuncInversionHom_alg a ha X
  rwa [aeval_X, RatFunc.algebraMap_X] at h

theorem ratFuncInversionHom_comp_self (a : K) (ha : a ≠ 0) : (ratFuncInversionHom a ha).comp (ratFuncInversionHom a ha) = RingHom.id _ := by
  have ha' : algebraMap K (RatFunc K) a ≠ 0 := (_root_.map_ne_zero _).2 ha
  refine artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.comp_apply, ratFuncInversionHom_C, RingHom.id_apply])
    ?_
  rw [RingHom.comp_apply, ratFuncInversionHom_X, map_div₀, ratFuncInversionHom_C, ratFuncInversionHom_X, RingHom.id_apply]
  field_simp [RatFunc.X_ne_zero]

theorem ratFuncInversionHom_phi (g : K →+* K) (a : K) (ha : a ≠ 0) (hg : g a = a) :
    (ratFuncCoeffMap g).comp (ratFuncInversionHom a ha) = (ratFuncInversionHom a ha).comp (ratFuncCoeffMap g) :=
  artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.comp_apply, ratFuncInversionHom_C, ratFuncCoeffMap_C])
    (by simp only [RingHom.comp_apply, ratFuncInversionHom_X, ratFuncCoeffMap_X, map_div₀, ratFuncCoeffMap_C, hg])

theorem ratFuncInversionHom_th (a : K) (ha : a ≠ 0) (ζ : K) (hζ : ζ ≠ 0) :
    (ratFuncInversionHom a ha).comp (ratFuncScaleX ζ hζ) = (ratFuncScaleX ζ⁻¹ (inv_ne_zero hζ)).comp (ratFuncInversionHom a ha) := by
  have hζ' : algebraMap K (RatFunc K) ζ ≠ 0 := (_root_.map_ne_zero _).2 hζ
  refine artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.comp_apply, ratFuncInversionHom_C, ratFuncScaleX_C]) ?_
  simp only [RingHom.comp_apply, ratFuncScaleX_X, ratFuncInversionHom_X, map_mul, map_div₀, ratFuncInversionHom_C, ratFuncScaleX_C,
    map_inv₀]
  field_simp [RatFunc.X_ne_zero]

def kloostermanRatFunc (a : K) : RatFunc K := RatFunc.X ^ 21 + (algebraMap K (RatFunc K) a / RatFunc.X) ^ 21

theorem kloostermanRatFunc_phi (g : K →+* K) (a : K) (hg : g a = a) : ratFuncCoeffMap g (kloostermanRatFunc a) = kloostermanRatFunc a := by
  unfold kloostermanRatFunc; simp only [map_add, map_pow, map_div₀, ratFuncCoeffMap_C, ratFuncCoeffMap_X, hg]

theorem kloostermanRatFunc_th (a ζ : K) (hζ : ζ ≠ 0) (h21 : ζ ^ 21 = 1) : ratFuncScaleX ζ hζ (kloostermanRatFunc a) = kloostermanRatFunc a := by
  have hζ' : algebraMap K (RatFunc K) ζ ^ 21 = 1 := by rw [← map_pow, h21, map_one]
  have hζ0 : algebraMap K (RatFunc K) ζ ≠ 0 := (_root_.map_ne_zero _).2 hζ
  unfold kloostermanRatFunc
  simp only [map_add, map_pow, map_div₀, ratFuncScaleX_C, ratFuncScaleX_X]
  rw [mul_pow, div_pow, div_pow, mul_pow, hζ', one_mul]

theorem ratFuncInversionHom_kloostermanRatFunc (a : K) (ha : a ≠ 0) : ratFuncInversionHom a ha (kloostermanRatFunc a) = kloostermanRatFunc a := by
  have ha' : algebraMap K (RatFunc K) a ≠ 0 := (_root_.map_ne_zero _).2 ha
  unfold kloostermanRatFunc
  simp only [map_add, map_pow, map_div₀, ratFuncInversionHom_C, ratFuncInversionHom_X]
  rw [add_comm]
  congr 2
  field_simp [RatFunc.X_ne_zero]

end G
end PadicSections
