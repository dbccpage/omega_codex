import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.LiftEndomorphism

noncomputable section

namespace PadicSections
namespace G
open Polynomial

variable {K : Type} [Field K] {p : ℕ} {f : K[X]}

theorem algebraMap_artinSchreierAdjoinRoot_eq_of (c : K) :
    algebraMap K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) c = AdjoinRoot.of _ (algebraMap K (RatFunc K) c) := rfl

theorem artinSchreierY_pow_sub_eq_ratFuncCoeffMap (g : K →+* K) (hf : f.map g = f) :
    artinSchreierY K p f ^ p - artinSchreierY K p f =
      AdjoinRoot.of _ (ratFuncCoeffMap g (algebraMap K[X] (RatFunc K) f)) := by
  rw [ratFuncCoeffMap_alg, hf, artinSchreierY_pow_sub_self]

def artinSchreierCoeffEnd (g : K →+* K) (hf : f.map g = f) :
    AdjoinRoot (artinSchreierRatFuncPoly K p f) →+* AdjoinRoot (artinSchreierRatFuncPoly K p f) :=
  artinSchreierLiftEnd (ratFuncCoeffMap g) (artinSchreierY K p f) (artinSchreierY_pow_sub_eq_ratFuncCoeffMap g hf)

theorem artinSchreierCoeffEnd_of (g : K →+* K) (hf : f.map g = f) (r : RatFunc K) :
    artinSchreierCoeffEnd (p := p) g hf (AdjoinRoot.of _ r) = AdjoinRoot.of _ (ratFuncCoeffMap g r) :=
  artinSchreierLiftEnd_of _ _ _ r

theorem artinSchreierCoeffEnd_y (g : K →+* K) (hf : f.map g = f) :
    artinSchreierCoeffEnd (p := p) g hf (artinSchreierY K p f) = artinSchreierY K p f :=
  artinSchreierLiftEnd_y _ _ _

theorem artinSchreierCoeffEnd_comp (g h : K →+* K) (hg : f.map g = f) (hh : f.map h = f) (hgh : f.map (g.comp h) = f) :
    artinSchreierCoeffEnd (p := p) (g.comp h) hgh = (artinSchreierCoeffEnd g hg).comp (artinSchreierCoeffEnd h hh) :=
  artinSchreierLiftEnd_ext _ _ (fun r => by
      rw [RingHom.comp_apply, artinSchreierCoeffEnd_of, artinSchreierCoeffEnd_of, artinSchreierCoeffEnd_of, ratFuncCoeffMap_comp,
        RingHom.comp_apply])
    (by rw [RingHom.comp_apply, artinSchreierCoeffEnd_y, artinSchreierCoeffEnd_y, artinSchreierCoeffEnd_y])

theorem artinSchreierCoeffEnd_id (hf : f.map (RingHom.id K) = f) :
    artinSchreierCoeffEnd (p := p) (RingHom.id K) hf = RingHom.id _ :=
  artinSchreierLiftEnd_ext _ _ (fun r => by rw [artinSchreierCoeffEnd_of, ratFuncCoeffMap_id]; rfl)
    (by rw [artinSchreierCoeffEnd_y]; rfl)

theorem artinSchreierCoeffEnd_C (g : K →+* K) (hf : f.map g = f) (c : K) :
    artinSchreierCoeffEnd (p := p) g hf (algebraMap K _ c) = algebraMap K _ (g c) := by
  rw [algebraMap_artinSchreierAdjoinRoot_eq_of, artinSchreierCoeffEnd_of, ratFuncCoeffMap_C]; rfl

theorem artinSchreierCoeffEnd_z (g : K →+* K) (hf : f.map g = f) :
    artinSchreierCoeffEnd (p := p) g hf (artinSchreierZ K p f) = artinSchreierZ K p f := by
  unfold artinSchreierZ; rw [artinSchreierCoeffEnd_of, ratFuncCoeffMap_X]

theorem frobenius_natCast_pow_char_artinSchreierAdjoinRoot [hp : Fact p.Prime] [CharP K p] [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (n : ℕ) :
    ((n : AdjoinRoot (artinSchreierRatFuncPoly K p f))) ^ p = n := by
  have : CharP (AdjoinRoot (artinSchreierRatFuncPoly K p f)) p :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot (artinSchreierRatFuncPoly K p f))).injective p
  rw [← map_natCast (ZMod.castHom (dvd_refl p) (AdjoinRoot (artinSchreierRatFuncPoly K p f))), ← map_pow, ZMod.pow_card]

theorem artinSchreierY_add_natCast_pow_sub_eq_ratFuncScaleX [hp : Fact p.Prime] [CharP K p] [Fact (Irreducible (artinSchreierRatFuncPoly K p f))]
    (ζ : K) (hζ : ζ ≠ 0) (hf : f.comp (C ζ * X) = f) (n : ℕ) :
    (artinSchreierY K p f + (n : AdjoinRoot (artinSchreierRatFuncPoly K p f))) ^ p - (artinSchreierY K p f + (n : AdjoinRoot (artinSchreierRatFuncPoly K p f))) =
      AdjoinRoot.of _ (ratFuncScaleX ζ hζ (algebraMap K[X] (RatFunc K) f)) := by
  have : CharP (AdjoinRoot (artinSchreierRatFuncPoly K p f)) p :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot (artinSchreierRatFuncPoly K p f))).injective p
  rw [ratFuncScaleX_alg, hf, ← artinSchreierY_pow_sub_self, add_pow_char, frobenius_natCast_pow_char_artinSchreierAdjoinRoot]
  ring

def artinSchreierScaleShiftEnd [Fact p.Prime] [CharP K p] [Fact (Irreducible (artinSchreierRatFuncPoly K p f))]
    (ζ : K) (hζ : ζ ≠ 0) (hf : f.comp (C ζ * X) = f) (n : ℕ) :
    AdjoinRoot (artinSchreierRatFuncPoly K p f) →+* AdjoinRoot (artinSchreierRatFuncPoly K p f) :=
  artinSchreierLiftEnd (ratFuncScaleX ζ hζ) (artinSchreierY K p f + (n : AdjoinRoot (artinSchreierRatFuncPoly K p f))) (artinSchreierY_add_natCast_pow_sub_eq_ratFuncScaleX ζ hζ hf n)

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial

variable {K : Type} [Field K] {p : ℕ} {f : K[X]}

theorem ratFuncScaleX_mul (ζ₁ ζ₂ : K) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) (h₁₂ : ζ₁ * ζ₂ ≠ 0) :
    ratFuncScaleX (ζ₁ * ζ₂) h₁₂ = (ratFuncScaleX ζ₁ h₁).comp (ratFuncScaleX ζ₂ h₂) :=
  artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.comp_apply, ratFuncScaleX_C])
    (by simp only [RingHom.comp_apply, ratFuncScaleX_X, map_mul, ratFuncScaleX_C]; ring)

theorem ratFuncScaleX_one (h : (1 : K) ≠ 0) : ratFuncScaleX (1 : K) h = RingHom.id _ :=
  artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.id_apply, ratFuncScaleX_C])
    (by simp only [RingHom.id_apply, ratFuncScaleX_X, map_one, one_mul])

theorem ratFuncCoeffMap_th (g : K →+* K) (ζ : K) (hζ : ζ ≠ 0) (hg : g ζ = ζ) :
    (ratFuncCoeffMap g).comp (ratFuncScaleX ζ hζ) = (ratFuncScaleX ζ hζ).comp (ratFuncCoeffMap g) :=
  artinSchreierLiftEnd_ratExt _ _ (fun c => by simp only [RingHom.comp_apply, ratFuncScaleX_C, ratFuncCoeffMap_C])
    (by simp only [RingHom.comp_apply, ratFuncScaleX_X, ratFuncCoeffMap_X, map_mul, ratFuncCoeffMap_C, hg])

section kap
variable [Fact p.Prime] [CharP K p] [Fact (Irreducible (artinSchreierRatFuncPoly K p f))]

theorem artinSchreierScaleShiftEnd_of (ζ : K) (hζ : ζ ≠ 0) (hf : f.comp (C ζ * X) = f) (n : ℕ) (r : RatFunc K) :
    artinSchreierScaleShiftEnd ζ hζ hf n (AdjoinRoot.of _ r) = AdjoinRoot.of _ (ratFuncScaleX ζ hζ r) :=
  artinSchreierLiftEnd_of _ _ _ r

theorem artinSchreierScaleShiftEnd_y (ζ : K) (hζ : ζ ≠ 0) (hf : f.comp (C ζ * X) = f) (n : ℕ) :
    artinSchreierScaleShiftEnd ζ hζ hf n (artinSchreierY K p f) = artinSchreierY K p f + (n : AdjoinRoot (artinSchreierRatFuncPoly K p f)) :=
  artinSchreierLiftEnd_y _ _ _

theorem artinSchreierScaleShiftEnd_C (ζ : K) (hζ : ζ ≠ 0) (hf : f.comp (C ζ * X) = f) (n : ℕ) (c : K) :
    artinSchreierScaleShiftEnd ζ hζ hf n (algebraMap K _ c) = algebraMap K _ c := by
  rw [algebraMap_artinSchreierAdjoinRoot_eq_of, artinSchreierScaleShiftEnd_of, ratFuncScaleX_C]

theorem artinSchreierScaleShiftEnd_z (ζ : K) (hζ : ζ ≠ 0) (hf : f.comp (C ζ * X) = f) (n : ℕ) :
    artinSchreierScaleShiftEnd ζ hζ hf n (artinSchreierZ K p f) = algebraMap K _ ζ * artinSchreierZ K p f := by
  unfold artinSchreierZ; rw [artinSchreierScaleShiftEnd_of, ratFuncScaleX_X, map_mul]; rfl

theorem artinSchreierScaleShiftEnd_mul (ζ₁ ζ₂ : K) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) (h₁₂ : ζ₁ * ζ₂ ≠ 0)
    (hf₁ : f.comp (C ζ₁ * X) = f) (hf₂ : f.comp (C ζ₂ * X) = f) (hf₁₂ : f.comp (C (ζ₁ * ζ₂) * X) = f)
    (n₁ n₂ n : ℕ) (hn : (n : AdjoinRoot (artinSchreierRatFuncPoly K p f)) = n₁ + n₂) :
    artinSchreierScaleShiftEnd (ζ₁ * ζ₂) h₁₂ hf₁₂ n = (artinSchreierScaleShiftEnd ζ₁ h₁ hf₁ n₁).comp (artinSchreierScaleShiftEnd ζ₂ h₂ hf₂ n₂) :=
  artinSchreierLiftEnd_ext _ _ (fun r => by
      rw [RingHom.comp_apply, artinSchreierScaleShiftEnd_of, artinSchreierScaleShiftEnd_of, artinSchreierScaleShiftEnd_of,
        ratFuncScaleX_mul ζ₁ ζ₂ h₁ h₂, RingHom.comp_apply])
    (by rw [RingHom.comp_apply, artinSchreierScaleShiftEnd_y, artinSchreierScaleShiftEnd_y, map_add, artinSchreierScaleShiftEnd_y, map_natCast,
      hn]; ring)

theorem artinSchreierScaleShiftEnd_one (h : (1 : K) ≠ 0) (hf : f.comp (C 1 * X) = f) :
    artinSchreierScaleShiftEnd (1 : K) h hf 0 = RingHom.id _ :=
  artinSchreierLiftEnd_ext _ _ (fun r => by rw [artinSchreierScaleShiftEnd_of, ratFuncScaleX_one]; rfl)
    (by rw [artinSchreierScaleShiftEnd_y, Nat.cast_zero, add_zero]; rfl)

theorem artinSchreierCoeffEnd_kap (g : K →+* K) (hg : f.map g = f) (ζ : K) (hζ : ζ ≠ 0) (hgζ : g ζ = ζ)
    (hf : f.comp (C ζ * X) = f) (n : ℕ) :
    (artinSchreierCoeffEnd g hg).comp (artinSchreierScaleShiftEnd ζ hζ hf n) = (artinSchreierScaleShiftEnd ζ hζ hf n).comp (artinSchreierCoeffEnd g hg) :=
  artinSchreierLiftEnd_ext _ _ (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierScaleShiftEnd_of, artinSchreierCoeffEnd_of, artinSchreierCoeffEnd_of,
        artinSchreierScaleShiftEnd_of, ← RingHom.comp_apply (ratFuncCoeffMap g), ratFuncCoeffMap_th g ζ hζ hgζ,
        RingHom.comp_apply])
    (by rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierScaleShiftEnd_y, artinSchreierCoeffEnd_y, map_add,
      artinSchreierCoeffEnd_y, map_natCast, artinSchreierScaleShiftEnd_y])

end kap

end G
end PadicSections
