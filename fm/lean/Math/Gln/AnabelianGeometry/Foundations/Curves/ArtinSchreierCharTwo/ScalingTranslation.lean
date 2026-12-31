import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.CoefficientAction
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Automorphisms

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K] {p : ℕ} {f : RatFunc K}

section kap
variable [hp : Fact p.Prime] [CharP K p] [Fact (Irreducible (artinSchreierPolyRatFunc K p f))]

omit hp in
theorem charP_artinSchreier_adjoinRoot : CharP (AdjoinRoot (artinSchreierPolyRatFunc K p f)) p :=
  charP_of_injective_algebraMap (algebraMap K (AdjoinRoot (artinSchreierPolyRatFunc K p f))).injective p

theorem artinSchreierCoordY_add_natCast_pow_sub (ζ : K) (hζ : ζ ≠ 0) (hf : ratFuncScaleX ζ hζ f = f) (n : ℕ) :
    (artinSchreierCoordY K p f + (n : AdjoinRoot (artinSchreierPolyRatFunc K p f))) ^ p - (artinSchreierCoordY K p f + (n : AdjoinRoot (artinSchreierPolyRatFunc K p f))) =
      AdjoinRoot.of _ (ratFuncScaleX ζ hζ f) := by
  have := charP_artinSchreier_adjoinRoot (K := K) (p := p) (f := f)
  have hn : ((n : AdjoinRoot (artinSchreierPolyRatFunc K p f))) ^ p = n := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) (AdjoinRoot (artinSchreierPolyRatFunc K p f))), ← map_pow, ZMod.pow_card]
  rw [hf, ← artinSchreierCoordY_pow_sub, add_pow_char, hn]
  ring

def artinSchreierScaleShiftHom (ζ : K) (hζ : ζ ≠ 0) (hf : ratFuncScaleX ζ hζ f = f) (n : ℕ) :
    AdjoinRoot (artinSchreierPolyRatFunc K p f) →+* AdjoinRoot (artinSchreierPolyRatFunc K p f) :=
  artinSchreierLiftHom (ratFuncScaleX ζ hζ) (artinSchreierCoordY K p f + (n : AdjoinRoot (artinSchreierPolyRatFunc K p f))) (artinSchreierCoordY_add_natCast_pow_sub ζ hζ hf n)

theorem artinSchreierScaleShiftHom_of (ζ : K) (hζ : ζ ≠ 0) (hf : ratFuncScaleX ζ hζ f = f) (n : ℕ) (r : RatFunc K) :
    artinSchreierScaleShiftHom ζ hζ hf n (AdjoinRoot.of _ r) = AdjoinRoot.of _ (ratFuncScaleX ζ hζ r) :=
  artinSchreierLiftHom_of _ _ _ r

theorem artinSchreierScaleShiftHom_y (ζ : K) (hζ : ζ ≠ 0) (hf : ratFuncScaleX ζ hζ f = f) (n : ℕ) :
    artinSchreierScaleShiftHom ζ hζ hf n (artinSchreierCoordY K p f) = artinSchreierCoordY K p f + (n : AdjoinRoot (artinSchreierPolyRatFunc K p f)) :=
  artinSchreierLiftHom_y _ _ _

theorem artinSchreierScaleShiftHom_C (ζ : K) (hζ : ζ ≠ 0) (hf : ratFuncScaleX ζ hζ f = f) (n : ℕ) (c : K) :
    artinSchreierScaleShiftHom ζ hζ hf n (algebraMap K _ c) = algebraMap K _ c := by
  rw [algebraMap_artinSchreier_eq_of, artinSchreierScaleShiftHom_of, ratFuncScaleX_C]

theorem artinSchreierScaleShiftHom_z (ζ : K) (hζ : ζ ≠ 0) (hf : ratFuncScaleX ζ hζ f = f) (n : ℕ) :
    artinSchreierScaleShiftHom ζ hζ hf n (artinSchreierCoordZ K p f) = algebraMap K _ ζ * artinSchreierCoordZ K p f := by
  unfold artinSchreierCoordZ; rw [artinSchreierScaleShiftHom_of, ratFuncScaleX_X, map_mul]; rfl

theorem artinSchreierScaleShiftHom_eq (ζ₁ ζ₂ : K) (e : ζ₁ = ζ₂) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0)
    (hf₁ : ratFuncScaleX ζ₁ h₁ f = f) (hf₂ : ratFuncScaleX ζ₂ h₂ f = f) (n₁ n₂ : ℕ) (en : n₁ = n₂) :
    artinSchreierScaleShiftHom ζ₁ h₁ hf₁ n₁ = artinSchreierScaleShiftHom ζ₂ h₂ hf₂ n₂ := by
  subst e; subst en; rfl

theorem artinSchreierScaleShiftHom_mul (ζ₁ ζ₂ : K) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) (h₁₂ : ζ₁ * ζ₂ ≠ 0)
    (hf₁ : ratFuncScaleX ζ₁ h₁ f = f) (hf₂ : ratFuncScaleX ζ₂ h₂ f = f) (hf₁₂ : ratFuncScaleX (ζ₁ * ζ₂) h₁₂ f = f)
    (n₁ n₂ n : ℕ) (hn : (n : AdjoinRoot (artinSchreierPolyRatFunc K p f)) = n₁ + n₂) :
    artinSchreierScaleShiftHom (ζ₁ * ζ₂) h₁₂ hf₁₂ n = (artinSchreierScaleShiftHom ζ₁ h₁ hf₁ n₁).comp (artinSchreierScaleShiftHom ζ₂ h₂ hf₂ n₂) :=
  artinSchreier_ringHom_ext _ _ (fun r => by
      rw [RingHom.comp_apply, artinSchreierScaleShiftHom_of, artinSchreierScaleShiftHom_of, artinSchreierScaleShiftHom_of,
        ratFuncScaleX_mul ζ₁ ζ₂ h₁ h₂, RingHom.comp_apply])
    (by rw [RingHom.comp_apply, artinSchreierScaleShiftHom_y, artinSchreierScaleShiftHom_y, map_add, artinSchreierScaleShiftHom_y, map_natCast,
      hn]; ring)

theorem artinSchreierScaleShiftHom_one (h : (1 : K) ≠ 0) (hf : ratFuncScaleX 1 h f = f) :
    artinSchreierScaleShiftHom (1 : K) h hf 0 = RingHom.id _ :=
  artinSchreier_ringHom_ext _ _ (fun r => by rw [artinSchreierScaleShiftHom_of, ratFuncScaleX_one]; rfl)
    (by rw [artinSchreierScaleShiftHom_y, Nat.cast_zero, add_zero]; rfl)

theorem artinSchreierCoeffHom_kap (g : K →+* K) (hg : ratFuncCoeffMap g f = f) (ζ : K) (hζ : ζ ≠ 0) (hgζ : g ζ = ζ)
    (hf : ratFuncScaleX ζ hζ f = f) (n : ℕ) :
    (artinSchreierCoeffHom g hg).comp (artinSchreierScaleShiftHom ζ hζ hf n) = (artinSchreierScaleShiftHom ζ hζ hf n).comp (artinSchreierCoeffHom g hg) :=
  artinSchreier_ringHom_ext _ _ (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierScaleShiftHom_of, artinSchreierCoeffHom_of, artinSchreierCoeffHom_of,
        artinSchreierScaleShiftHom_of, ← RingHom.comp_apply (ratFuncCoeffMap g), ratFuncCoeffMap_th g ζ hζ hgζ,
        RingHom.comp_apply])
    (by rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierScaleShiftHom_y, artinSchreierCoeffHom_y, map_add,
      artinSchreierCoeffHom_y, map_natCast, artinSchreierScaleShiftHom_y])

theorem artinSchreierInversionHom_kap (a : K) (ha : a ≠ 0) (hfa : ratFuncInversionHom a ha f = f) (ζ : K) (hζ : ζ ≠ 0)
    (hf : ratFuncScaleX ζ hζ f = f) (hf' : ratFuncScaleX ζ⁻¹ (inv_ne_zero hζ) f = f) (n : ℕ) :
    (artinSchreierInversionHom a ha hfa).comp (artinSchreierScaleShiftHom ζ hζ hf n) =
      (artinSchreierScaleShiftHom ζ⁻¹ (inv_ne_zero hζ) hf' n).comp (artinSchreierInversionHom a ha hfa) :=
  artinSchreier_ringHom_ext _ _ (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierScaleShiftHom_of, artinSchreierInversionHom_of, artinSchreierInversionHom_of,
        artinSchreierScaleShiftHom_of, ← RingHom.comp_apply (ratFuncInversionHom a ha), ratFuncInversionHom_th a ha ζ hζ, RingHom.comp_apply])
    (by rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierScaleShiftHom_y, artinSchreierInversionHom_y, map_add,
      artinSchreierInversionHom_y, map_natCast, artinSchreierScaleShiftHom_y])

end kap

end G
end PadicSections
