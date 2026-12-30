import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.TwistUniqueness

namespace PadicSections.G.FreeP2Ops

open Polynomial PadicSections.G PadicSections.G.TwistComposition₂ PadicSections.G.FreeP2Twist

theorem mem_good_set_of_character_eq {D : FreeP2Datum} (H : D.Hyp) {v : D.Om} {Y : D.A} {s : D.k0 →+* D.k}
    (hY : Y ∉ D.k)
    (hv : ∀ c : D.k0, ∃ hne : v - (c : D.Om) ≠ 0,
      D.ka (Units.mk0 _ hne) = D.br (Units.mk0 _ (nz D hY (s c)))) :
    v ∉ D.k0 ∧ v ∈ D.GG ∧ RingHomTwistCondition D v Y s := by
  have hvk : v ∉ D.k0 := fun hm => (hv ⟨v, hm⟩).1 (sub_self v)
  obtain ⟨h0, k0'⟩ := hv 0
  obtain ⟨h1', k1'⟩ := hv 1
  have hvGG : v ∈ D.GG := by
    by_contra hn
    have hz : ((Units.mk0 _ h1' : D.Omˣ) : D.Om) = ((Units.mk0 _ h0 : D.Omˣ) : D.Om) - 1 := by
      simp
    have hk : D.ka (Units.mk0 _ h0) ≠ 1 := by
      rw [k0']; intro h; apply hY
      have := (D.kernelCondition _).mp h; simpa using this
    have hn' : ((Units.mk0 _ h0 : D.Omˣ) : D.Om) ∉ D.GG := by
      simp only [Units.val_mk0, ZeroMemClass.coe_zero, sub_zero]; exact hn
    rcases H.p0 _ _ hn' hk hz with h | h
    · rw [k1'] at h; apply hY
      have := (D.kernelCondition _).mp h
      simp only [Units.val_mk0, map_one, OneMemClass.coe_one] at this
      have := D.k.add_mem this D.k.one_mem; simpa using this
    · rw [k1', k0'] at h
      obtain ⟨t, ht⟩ := ratio D h
      simp only [Units.val_mk0, map_one, map_zero, OneMemClass.coe_one, ZeroMemClass.coe_zero,
        sub_zero] at ht
      have := (eq_zero_and_eq_zero_of_mul_add_eq_zero_of_notMem D hY (D.k.sub_mem D.k.one_mem t.2) (D.k.neg_mem D.k.one_mem)
        (by linear_combination ht)).2
      exact one_ne_zero (neg_eq_zero.mp this)
  have hvGG2 := hvGG
  obtain ⟨-, y, si, hG'⟩ := hvGG
  have hG := (hasTwistedCharacterValue_iff D _ _ _).mp hG'
  obtain ⟨e1, e2⟩ := core D hG.1 hY ((si : D.k →+* D.k).comp D.io) s (fun c => by
    obtain ⟨hne, kc⟩ := hv c
    rw [← kc]; symm
    exact lin D hG c _ _ rfl rfl)
  refine ⟨hvk, hvGG2, ?_⟩
  rw [← e2, ← e1]; exact hG

theorem uniq {D : FreeP2Datum} {u : D.Om} {y y' : D.A} {s s' : D.k0 →+* D.k}
    (h : RingHomTwistCondition D u y s) (h' : RingHomTwistCondition D u y' s') (hu : u ∉ D.k0) : y = y' ∧ s = s' :=
  core D h.1 h'.1 s s' (fun c => by
    rw [← lin D h c (Units.mk0 _ (nzO hu c)) (Units.mk0 _ (nz D h.1 (s c))) rfl rfl,
      lin D h' c (Units.mk0 _ (nzO hu c)) (Units.mk0 _ (nz D h'.1 (s' c))) rfl rfl])

theorem diff {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (H : D.Hyp) (hu1 : u1 ∉ D.k0) (hu2 : u2 ∉ D.k0)
    (h1 : RingHomTwistCondition D u1 g1 s1) (h2 : RingHomTwistCondition D u2 g2 s2) (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    u1 - u2 ∉ D.k0 ∧ u1 - u2 ∈ D.GG ∧ RingHomTwistCondition D (u1 - u2) (g1 - g2) s1 := by
  obtain ⟨-, hf⟩ := TwistUniqueness.twist H hu1 hu2 h1 h2 hind
  have hY : g1 - g2 ∉ D.k := by
    intro hm
    set t : D.k := ⟨_, hm⟩ with htd
    have ht : (t : D.A) = g1 - g2 := rfl
    have := (hind (-t) 1 (-1) (by push_cast; rw [ht]; ring)).2.1
    exact one_ne_zero this
  exact mem_good_set_of_character_eq H hY (fun c => ⟨(hf c).1, (hf c).2 _ _ rfl rfl⟩)

theorem scal {D : FreeP2Datum} {u : D.Om} {y : D.A} {s : D.k0 →+* D.k} (hu : u ∉ D.k0)
    (h : RingHomTwistCondition D u y s) (c : D.k0) (hc : c ≠ 0) :
    (c : D.Om) * u ∉ D.k0 ∧ RingHomTwistCondition D ((c : D.Om) * u) ((s c : D.A) * y) s := by
  have hh : ∀ d : D.k0, algebraMap D.k0[X] (RatFunc D.k0) (Polynomial.C c * Polynomial.X)
      ≠ RatFunc.C d := by
    intro d hd
    rw [← RatFunc.algebraMap_C] at hd
    have := congrArg (fun p => Polynomial.coeff p 1)
      (IsFractionRing.injective D.k0[X] (RatFunc D.k0) hd)
    simp at this
    exact hc this
  have := comp D hu h _ hh
  simp only [RatFunc.eval_algebraMap] at this
  simpa using this

theorem sq {D : FreeP2Datum} {u : D.Om} {y : D.A} {s : D.k0 →+* D.k} (hu : u ∉ D.k0)
    (h : RingHomTwistCondition D u y s) : u ^ 2 ∉ D.k0 ∧ RingHomTwistCondition D (u ^ 2) (y ^ 2) s := by
  have hh : ∀ d : D.k0, algebraMap D.k0[X] (RatFunc D.k0) (Polynomial.X ^ 2) ≠ RatFunc.C d := by
    intro d hd
    rw [← RatFunc.algebraMap_C] at hd
    have := congrArg (fun p => Polynomial.coeff p 2)
      (IsFractionRing.injective D.k0[X] (RatFunc D.k0) hd)
    simp at this
  have := comp D hu h _ hh
  simp only [RatFunc.eval_algebraMap] at this
  simpa using this

theorem quot {D : FreeP2Datum} {u1 u2 : D.Om} {g1 g2 : D.A} {s1 s2 : D.k0 →+* D.k} (H : D.Hyp) (hu1 : u1 ∉ D.k0) (hu2 : u2 ∉ D.k0)
    (h1 : RingHomTwistCondition D u1 g1 s1) (h2 : RingHomTwistCondition D u2 g2 s2) (hind : ∀ a b c : D.k, (a : D.A) + b * g1 + c * g2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    u1 / u2 ∉ D.k0 ∧ u1 / u2 ∈ D.GG ∧ RingHomTwistCondition D (u1 / u2) (g1 / g2) s1 := by
  obtain ⟨hs, -⟩ := TwistUniqueness.twist H hu1 hu2 h1 h2 hind
  subst hs
  have hu20 : u2 ≠ 0 := fun h => hu2 (h ▸ D.k0.zero_mem)
  have hg20 : g2 ≠ 0 := fun h => h2.1 (h ▸ D.k.zero_mem)
  have hu10 : u1 ≠ 0 := fun h => hu1 (h ▸ D.k0.zero_mem)
  have hg10 : g1 ≠ 0 := fun h => h1.1 (h ▸ D.k.zero_mem)
  have hY : g1 / g2 ∉ D.k := by
    intro hm
    set t : D.k := ⟨_, hm⟩ with htd
    have ht : (t : D.A) = g1 / g2 := rfl
    have e : g1 / g2 * g2 = g1 := div_mul_cancel₀ _ hg20
    have := (hind 0 1 (-t) (by push_cast; rw [ht]; linear_combination -e)).2.1
    exact one_ne_zero this
  have k2 := lin D h2 0 (Units.mk0 u2 hu20) (Units.mk0 g2 hg20) (by simp) (by simp)
  refine mem_good_set_of_character_eq H hY (fun c => ?_)
  by_cases hc : c = 0
  · subst hc
    have hne : u1 / u2 - ((0 : D.k0) : D.Om) ≠ 0 := by simp [hu10, hu20]
    refine ⟨hne, ?_⟩
    have k1 := lin D h1 0 (Units.mk0 u1 hu10) (Units.mk0 g1 hg10) (by simp) (by simp)
    have ex : Units.mk0 _ hne = Units.mk0 u1 hu10 / Units.mk0 u2 hu20 := Units.ext (by simp)
    have ey : Units.mk0 _ (nz D hY (s1 0)) = Units.mk0 g1 hg10 / Units.mk0 g2 hg20 :=
      Units.ext (by simp)
    rw [ex, ey, _root_.map_div, _root_.map_div, k1, k2]
  · obtain ⟨hv2, hG2⟩ := scal hu2 h2 c hc
    have hsc : (s1 c : D.A) ≠ 0 := by
      have : s1 c ≠ 0 := (map_ne_zero s1).mpr hc
      exact_mod_cast this
    have hind' : ∀ a b d : D.k, (a : D.A) + b * g1 + d * ((s1 c : D.A) * g2) = 0 →
        a = 0 ∧ b = 0 ∧ d = 0 := by
      intro a b d h
      obtain ⟨ha, hb, hd⟩ := hind a b (d * s1 c) (by push_cast; linear_combination h)
      refine ⟨ha, hb, ?_⟩
      have := congrArg Subtype.val hd
      push_cast at this
      exact Subtype.ext (by simpa [hsc] using this)
    obtain ⟨-, hf⟩ := TwistUniqueness.twist H hu1 hv2 h1 hG2 hind'
    obtain ⟨hne0, kf⟩ := hf 0
    have hne : u1 / u2 - (c : D.Om) ≠ 0 := by
      intro h; apply hne0
      rw [sub_eq_zero, div_eq_iff hu20] at h
      rw [h]; simp
    refine ⟨hne, ?_⟩
    have kq := kf (Units.mk0 _ hne0) (Units.mk0 _ (nz D hY (s1 c)) * Units.mk0 g2 hg20) rfl
      (by simp only [Units.val_mul, Units.val_mk0, map_zero, ZeroMemClass.coe_zero, sub_zero]
          rw [sub_mul, div_mul_cancel₀ _ hg20])
    have ex : Units.mk0 _ hne = Units.mk0 _ hne0 / Units.mk0 u2 hu20 := Units.ext (by
      simp only [Units.val_div_eq_div_val, Units.val_mk0, ZeroMemClass.coe_zero, sub_zero]
      rw [sub_div, mul_div_cancel_right₀ _ hu20])
    rw [ex, _root_.map_div, kq, k2, map_mul, mul_div_cancel_right]

theorem quad {D : FreeP2Datum} {y : D.A} (hy : y ∉ D.k) (a b c : D.k)
    (h : (a : D.A) * y ^ 2 + b * y + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hP := RatFuncEvalTranscendental₂.trans_of_closed D.k D.k_closed hy
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (by simpa using h)
  have e2 := congrArg (fun p => Polynomial.coeff p 2) hP
  have e1 := congrArg (fun p => Polynomial.coeff p 1) hP
  have e0 := congrArg (fun p => Polynomial.coeff p 0) hP
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at e2 e1 e0
  exact ⟨e2, e1, e0⟩

end PadicSections.G.FreeP2Ops
