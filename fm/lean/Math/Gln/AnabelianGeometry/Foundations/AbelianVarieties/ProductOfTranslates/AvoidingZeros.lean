import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.AvoidingZeros

variable {M Ω : Type} [AddCommGroup M] [Field Ω]

def TranslatesAvoidZeros (f : M → Ω) : Prop :=
  ∀ F : Finset M, ∃ Z : M, ∀ x ∈ F, f (Z + x) ≠ 0 ∧ f (x - Z) ≠ 0

def H3 (f : M → Ω) (t c : M) (b : Ω) : Prop :=
  ∀ U V W : M, U + V + W = c → f (U + t) * f (V + t) * f (W + t) = b * (f U * f V * f W)

def rh (f : M → Ω) (t U : M) : Ω := f (U + t) / f U

variable {f : M → Ω} {t c : M} {b : Ω}

theorem zero_fwd (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) (U : M) (hU : f U = 0) : f (U + t) = 0 := by
  obtain ⟨Z, hZ⟩ := hA {t, c - U + t}
  have h1 := (hZ t (by simp)).1
  have h2 := (hZ (c - U + t) (by simp)).2
  have e := hH U Z (c - U - Z) (by abel)
  rw [hU, zero_mul, zero_mul, mul_zero] at e
  have e2 : c - U - Z + t = c - U + t - Z := by abel
  rw [e2] at e
  rcases mul_eq_zero.1 e with e | e
  · rcases mul_eq_zero.1 e with e | e
    · exact e
    · exact absurd e h1
  · exact absurd e h2

theorem eq_zero_of_apply_add_eq_zero (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) (U : M) (hU : f (U + t) = 0) :
    f U = 0 := by
  obtain ⟨Z, hZ⟩ := hA {0, c - U}
  have h1 := (hZ 0 (by simp)).1
  have h2 := (hZ (c - U) (by simp)).2
  rw [add_zero] at h1
  have e := hH U Z (c - U - Z) (by abel)
  rw [hU, zero_mul, zero_mul] at e
  have e3 := (mul_eq_zero.1 e.symm).resolve_left hb
  rcases mul_eq_zero.1 e3 with e | e
  · rcases mul_eq_zero.1 e with e | e
    · exact e
    · exact absurd e h1
  · exact absurd e h2

theorem rh_ne_zero (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) {U : M} (hU : f U ≠ 0) : rh f t U ≠ 0 :=
  div_ne_zero (fun e => hU (eq_zero_of_apply_add_eq_zero hb hH hA U e)) hU

theorem triple (hH : H3 f t c b) {U V W : M} (hU : f U ≠ 0) (hV : f V ≠ 0) (hW : f W ≠ 0)
    (hs : U + V + W = c) : rh f t U * rh f t V * rh f t W = b := by
  unfold rh
  rw [div_mul_div_comm, div_mul_div_comm, hH U V W hs, mul_div_assoc, div_self, mul_one]
  exact mul_ne_zero (mul_ne_zero hU hV) hW

theorem ps (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) {U V U' V' W : M} (hU : f U ≠ 0) (hV : f V ≠ 0)
    (hU' : f U' ≠ 0) (hV' : f V' ≠ 0) (hW : f W ≠ 0) (hs : U + V + W = c) (hs' : U' + V' + W = c) :
    rh f t U * rh f t V = rh f t U' * rh f t V' := by
  have e1 := triple hH hU hV hW hs
  have e2 := triple hH hU' hV' hW hs'
  exact mul_right_cancel₀ (rh_ne_zero hb hH hA hW) (e1.trans e2.symm)

theorem kk (hb : b ≠ 0) (hH : H3 f t c b) (hA : TranslatesAvoidZeros f) {U e Z : M} (hU : f U ≠ 0) (hUe : f (U + e) ≠ 0)
    (hZ : f Z ≠ 0) (hZe : f (Z + e) ≠ 0) (hW : f (c - U - e - Z) ≠ 0) :
    rh f t (U + e) * rh f t Z = rh f t U * rh f t (Z + e) :=
  ps hb hH hA hUe hZ hU hZe hW (by abel) (by abel)

end PadicSections.G.AvoidingZeros
