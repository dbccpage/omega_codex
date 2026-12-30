import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.AvoidingZeros

noncomputable section

open Classical

namespace PadicSections.G.ThreeFactors

open PadicSections.G.AvoidingZeros

variable {M Ω : Type} [AddCommGroup M] [Field Ω]
variable {f : M → Ω} {t c : M} {b : Ω}

def zp (hA : TranslatesAvoidZeros f) (e : M) : M := Classical.choose (hA {0, e})

theorem apply_zp_ne_zero_and_add_ne_zero (hA : TranslatesAvoidZeros f) (e : M) : f (zp hA e) ≠ 0 ∧ f (zp hA e + e) ≠ 0 := by
  have h := Classical.choose_spec (hA {0, e})
  refine ⟨?_, (h e (by simp)).1⟩
  have := (h 0 (by simp)).1
  rwa [add_zero] at this

def dl (t : M) (hA : TranslatesAvoidZeros f) (e : M) : Ω := rh f t (zp hA e + e) / rh f t (zp hA e)

theorem ratioIncrement_ne_zero (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) (e : M) : dl t hA e ≠ 0 :=
  div_ne_zero (rh_ne_zero hb hH hA (apply_zp_ne_zero_and_add_ne_zero hA e).2) (rh_ne_zero hb hH hA (apply_zp_ne_zero_and_add_ne_zero hA e).1)

theorem ratioIncrement_spec (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) {U e : M} (hU : f U ≠ 0)
    (hUe : f (U + e) ≠ 0) : rh f t (U + e) = dl t hA e * rh f t U := by
  set Z := zp hA e with hZdef
  obtain ⟨hZ, hZe⟩ := apply_zp_ne_zero_and_add_ne_zero hA e
  obtain ⟨W, hW⟩ := hA {0, e, c - U - e, c - Z - e}
  have w0 := (hW 0 (by simp)).1
  rw [add_zero] at w0
  have we := (hW e (by simp)).1
  have w1 := (hW (c - U - e) (by simp)).2
  have w2 := (hW (c - Z - e) (by simp)).2
  have k1 := kk hb hH hA (e := e) (Z := W) hU hUe w0 we w1
  have k2 := kk hb hH hA (e := e) (Z := W) hZ hZe w0 we w2
  have rW := rh_ne_zero hb hH hA w0
  have rU := rh_ne_zero hb hH hA hU
  have rZ := rh_ne_zero hb hH hA hZ
  have e1 : rh f t (U + e) = rh f t U * rh f t (W + e) / rh f t W := eq_div_of_mul_eq rW k1
  have e2 : dl t hA e = rh f t (W + e) / rh f t W := by
    show rh f t (Z + e) / rh f t Z = _
    rw [div_eq_div_iff rZ rW, k2]; ring
  rw [e1, e2]; ring

theorem ratioIncrement_add (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) (d e : M) :
    dl t hA (d + e) = dl t hA d * dl t hA e := by
  obtain ⟨U, hU⟩ := hA {0, d, d + e}
  have u0 := (hU 0 (by simp)).1
  rw [add_zero] at u0
  have ud := (hU d (by simp)).1
  have ude := (hU (d + e) (by simp)).1
  have ude' : f (U + d + e) ≠ 0 := by rwa [add_assoc]
  have e1 := ratioIncrement_spec hb hH hA u0 ude
  have e2 := ratioIncrement_spec hb hH hA ud ude'
  have e3 := ratioIncrement_spec hb hH hA u0 ud
  rw [← add_assoc, e2, e3] at e1
  have rU := rh_ne_zero hb hH hA u0
  have : (dl t hA e * dl t hA d) * rh f t U = dl t hA (d + e) * rh f t U := by rw [← e1]; ring
  rw [mul_right_cancel₀ rU this.symm]; ring

theorem exists_character_translate_eq_of_three_factors (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) :
    ∃ (η : M →+ Additive Ωˣ) (a' : Ωˣ),
      ∀ U, f (U + t) = (a' : Ω) * ((Additive.toMul (η U) : Ωˣ) : Ω) * f U := by
  let du : M → Ωˣ := fun e => Units.mk0 (dl t hA e) (ratioIncrement_ne_zero hb hH hA e)
  have d0 : dl t hA 0 = 1 := by
    have h := ratioIncrement_add hb hH hA (0 : M) 0
    rw [add_zero] at h
    have hn := ratioIncrement_ne_zero hb hH hA (0 : M)
    have : dl t hA 0 * 1 = dl t hA 0 * dl t hA 0 := by rw [mul_one]; exact h
    exact (mul_left_cancel₀ hn this).symm
  let η : M →+ Additive Ωˣ :=
    { toFun := fun e => Additive.ofMul (du e)
      map_zero' := by
        show Additive.ofMul (du 0) = Additive.ofMul 1
        congr 1; exact Units.ext d0
      map_add' := by
        intro d e
        show Additive.ofMul (du (d + e)) = Additive.ofMul (du d * du e)
        congr 1; exact Units.ext (ratioIncrement_add hb hH hA d e) }
  obtain ⟨U0, hU0⟩ := hA {0}
  have u0 := (hU0 0 (by simp)).1
  rw [add_zero] at u0
  have rU0 := rh_ne_zero hb hH hA u0
  have dU0 := ratioIncrement_ne_zero hb hH hA U0
  refine ⟨η, Units.mk0 (rh f t U0 / dl t hA U0) (div_ne_zero rU0 dU0), fun U => ?_⟩
  have hη : ((Additive.toMul (η U) : Ωˣ) : Ω) = dl t hA U := rfl
  rw [hη, Units.val_mk0]
  by_cases hU : f U = 0
  · rw [hU, mul_zero]; exact zero_fwd hH hA U hU
  · have e1 := ratioIncrement_spec hb hH hA (e := U - U0) u0 (by rwa [add_sub_cancel])
    rw [add_sub_cancel] at e1
    have e2 := ratioIncrement_add hb hH hA (U - U0) U0
    rw [sub_add_cancel] at e2
    have e3 : f (U + t) = rh f t U * f U := (div_mul_cancel₀ _ hU).symm
    rw [e3, e1]
    have e4 : dl t hA (U - U0) = dl t hA U / dl t hA U0 := eq_div_of_mul_eq dU0 e2.symm
    rw [e4]; field_simp

end PadicSections.G.ThreeFactors
