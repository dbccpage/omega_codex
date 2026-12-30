import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.TwistComposition

namespace PadicSections.G.FreeP2Twist

open PadicSections.G PadicSections.G.TwistComposition₂

theorem nzO {D : FreeP2Datum} {u : D.Om} (hu : u ∉ D.k0) (t : D.k0) : u - (t : D.Om) ≠ 0 :=
  fun h => hu (by rw [sub_eq_zero.mp h]; exact t.2)

theorem atMostOne {D : FreeP2Datum} (P : D.k0 → Prop) (hP : ∀ e e', P e → P e' → e = e') :
    ∃ b, ∀ e, P e → e = b := by
  by_cases h : ∃ e, P e
  · obtain ⟨b, hb⟩ := h; exact ⟨b, fun e he => hP e b he hb⟩
  · push Not at h; exact ⟨0, fun e he => absurd he (h e)⟩

theorem w_ne {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (hu1 : u1 ∉ D.k0) (h1 : RingHomTwistCondition D u1 g1 s1) (h2 : RingHomTwistCondition D u2 g2 s2)
    (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) (c : D.k0) : u1 - u2 - (c : D.Om) ≠ 0 := by
  intro h0
  have hu10 : u1 ≠ 0 := fun h => hu1 (h ▸ D.k0.zero_mem)
  have hg1 : g1 ≠ 0 := fun h => h1.1 (h ▸ D.k.zero_mem)
  have k1 := lin D h1 0 (Units.mk0 u1 hu10) (Units.mk0 g1 hg1) (by simp) (by simp)
  have k2 := lin D h2 (-c) (Units.mk0 u1 hu10) (Units.mk0 _ (nz D h2.1 (s2 (-c))))
    (by simp only [Units.val_mk0]; push_cast; linear_combination h0) rfl
  rw [k1] at k2
  obtain ⟨t, ht⟩ := ratio D k2
  simp only [Units.val_mk0] at ht
  have := (hind (t * s2 (-c)) 1 (-t) (by push_cast; linear_combination ht)).2.1
  exact one_ne_zero this

theorem good {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (H : D.Hyp) (hu1 : u1 ∉ D.k0) (hu2 : u2 ∉ D.k0)
    (h1 : RingHomTwistCondition D u1 g1 s1) (h2 : RingHomTwistCondition D u2 g2 s2) (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (c e : D.k0) (hw : u1 - u2 - (c : D.Om) ≠ 0)
    (n1 : D.ka (Units.mk0 _ hw) ≠ D.br (Units.mk0 _ (nz D h2.1 (s2 e))))
    (n2 : D.ka (Units.mk0 _ hw) ≠ D.br (Units.mk0 _ (nz D h1.1 (s1 (c + e))))) :
    ∃ la : D.k, ∃ T : D.Aˣ, (T : D.A) = la * (g1 - s1 (c + e)) - (g2 - s2 e) ∧
      D.ka (Units.mk0 _ hw) = D.br T := by
  set W := Units.mk0 _ hw with hWd
  set U1 := Units.mk0 _ (nzO hu1 (c + e)) with hU1d
  set U2 := Units.mk0 _ (nzO hu2 e) with hU2d
  set G1 := Units.mk0 _ (nz D h1.1 (s1 (c + e))) with hG1d
  set G2 := Units.mk0 _ (nz D h2.1 (s2 e)) with hG2d
  have k1 : D.ka U1 = D.br G1 := lin D h1 (c + e) U1 G1 rfl rfl
  have k2 : D.ka U2 = D.br G2 := lin D h2 e U2 G2 rfl rfl
  have hz1 : ((W / U2 : D.Omˣ) : D.Om) = ((U1 / U2 : D.Omˣ) : D.Om) - 1 := by
    have hU2 : (U2 : D.Om) ≠ 0 := U2.ne_zero
    simp only [Units.val_div_eq_div_val]
    rw [eq_sub_iff_add_eq, div_add_one hU2]
    congr 1
    simp only [hWd, hU1d, hU2d, Units.val_mk0]; push_cast; ring
  have kz : D.ka (U1 / U2) = D.br (G1 / G2) := by rw [map_div, map_div, k1, k2]
  have zGG : ((U1 / U2 : D.Omˣ) : D.Om) ∈ D.GG := by
    by_contra hn
    have hkz : D.ka (U1 / U2) ≠ 1 := by
      rw [kz, map_div, Ne, div_eq_one]
      intro he
      obtain ⟨t, ht⟩ := ratio D he
      simp only [hG1d, hG2d, Units.val_mk0, map_add] at ht
      have := (hind (-(s1 c + s1 e) + t * s2 e) 1 (-t)
        (by push_cast at ht ⊢; linear_combination ht)).2.1
      exact one_ne_zero this
    rcases H.p0 _ _ hn hkz hz1 with h0 | h0
    · apply n1
      rw [map_div, div_eq_one] at h0
      rw [h0, k2]
    · apply n2
      rw [map_div, map_div, div_left_inj] at h0
      rw [h0, k1]
  obtain ⟨-, yz, siz, hG'⟩ := zGG
  have hG := (hasTwistedCharacterValue_iff D _ _ _).mp hG'
  have hyz0 : yz ≠ 0 := fun h => hG.1 (h ▸ D.k.zero_mem)
  have kz0 := lin D hG 0 (U1 / U2) (Units.mk0 yz hyz0) (by simp) (by simp)
  rw [kz] at kz0
  obtain ⟨la, hla⟩ := ratio D kz0.symm
  simp only [Units.val_mk0, Units.val_div_eq_div_val] at hla
  have kz1 := lin D hG 1 (W / U2)
    (Units.mk0 _ (nz D hG.1 (((siz : D.k →+* D.k).comp D.io) 1))) (by rw [hz1]; simp) rfl
  refine ⟨la, Units.mk0 _ (nz D hG.1 (((siz : D.k →+* D.k).comp D.io) 1)) * G2, ?_, ?_⟩
  · have hG1v : (G1 : D.A) = g1 - s1 (c + e) := rfl
    have hG2v : (G2 : D.A) = g2 - s2 e := rfl
    simp only [Units.val_mul, Units.val_mk0, map_one, OneMemClass.coe_one]
    rw [hla, sub_mul, mul_assoc, div_mul_cancel₀ _ G2.ne_zero, one_mul, hG1v, hG2v]
  · calc D.ka W = D.ka (W / U2 * U2) := by rw [div_mul_cancel]
      _ = _ := by rw [map_mul, kz1, k2, map_mul]

theorem cmp {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) {c e e' : D.k0} {la la' : D.k} {T T' : D.Aˣ}
    (hT : (T : D.A) = la * (g1 - s1 (c + e)) - (g2 - s2 e))
    (hT' : (T' : D.A) = la' * (g1 - s1 (c + e')) - (g2 - s2 e'))
    (hTT : D.br T = D.br T') :
    la = la' ∧ (s2 e : D.A) - la * s1 e = s2 e' - la * s1 e' := by
  obtain ⟨t, ht⟩ := ratio D hTT
  rw [hT, hT'] at ht
  simp only [map_add] at ht
  push_cast at ht
  obtain ⟨ha, hb, hc⟩ := hind (-(la * (s1 c + s1 e)) + s2 e + t * la' * (s1 c + s1 e') - t * s2 e')
    (la - t * la') (t - 1) (by push_cast; linear_combination ht)
  have hc' : (t : D.A) = 1 := by
    have := congrArg Subtype.val hc; push_cast at this; linear_combination this
  have hb' : (la : D.A) = la' := by
    have := congrArg Subtype.val hb; push_cast at this; rw [hc'] at this; linear_combination this
  refine ⟨Subtype.ext hb', ?_⟩
  have := congrArg Subtype.val ha
  push_cast at this
  rw [hc', ← hb'] at this
  linear_combination this

theorem exceptional_constant_unique_right {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (h2 : RingHomTwistCondition D u2 g2 s2) (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) (W : D.Omˣ) :
    ∀ e e' : D.k0, D.ka W = D.br (Units.mk0 _ (nz D h2.1 (s2 e))) →
      D.ka W = D.br (Units.mk0 _ (nz D h2.1 (s2 e'))) → e = e' := by
  intro e e' he he'
  rw [he] at he'
  obtain ⟨t, ht⟩ := ratio D he'
  simp only [Units.val_mk0] at ht
  obtain ⟨ha, -, hc⟩ := hind (-(s2 e) + t * s2 e') 0 (1 - t) (by push_cast; linear_combination ht)
  have hc' : (t : D.A) = 1 := by
    have := congrArg Subtype.val hc; push_cast at this; linear_combination -this
  have := congrArg Subtype.val ha
  push_cast at this
  rw [hc'] at this
  exact s2.injective (Subtype.ext (by linear_combination -this))

theorem exceptional_constant_unique_shifted_left {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (h1 : RingHomTwistCondition D u1 g1 s1) (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) (W : D.Omˣ) (c : D.k0) :
    ∀ e e' : D.k0, D.ka W = D.br (Units.mk0 _ (nz D h1.1 (s1 (c + e)))) →
      D.ka W = D.br (Units.mk0 _ (nz D h1.1 (s1 (c + e')))) → e = e' := by
  intro e e' he he'
  rw [he] at he'
  obtain ⟨t, ht⟩ := ratio D he'
  simp only [Units.val_mk0] at ht
  obtain ⟨ha, hb, -⟩ := hind (-(s1 (c + e)) + t * s1 (c + e')) (1 - t) 0
    (by push_cast; linear_combination ht)
  have hb' : (t : D.A) = 1 := by
    have := congrArg Subtype.val hb; push_cast at this; linear_combination -this
  have := congrArg Subtype.val ha
  push_cast at this
  rw [hb'] at this
  exact add_left_cancel (s1.injective (Subtype.ext (by linear_combination -this)))

end PadicSections.G.FreeP2Twist
