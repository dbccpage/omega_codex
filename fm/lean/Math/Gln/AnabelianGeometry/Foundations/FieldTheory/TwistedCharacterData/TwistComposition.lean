import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.RationalFunctionEvaluation

namespace PadicSections.G.TwistComposition₂

open Polynomial PadicSections.G

variable (D : FreeP2Datum)

def RingHomTwistCondition (u : D.Om) (y : D.A) (s : D.k0 →+* D.k) : Prop :=
  y ∉ D.k ∧ ∀ (h : RatFunc D.k0) (x : D.Omˣ) (y' : D.Aˣ),
    (x : D.Om) = RatFunc.eval D.k0.subtype u h →
    (y' : D.A) = RatFunc.eval (D.k.subtype.comp s) y h → D.ka x = D.br y'

theorem hasTwistedCharacterValue_iff (u : D.Om) (y : D.A) (si : D.k ≃+* D.k) :
    D.HasTwistedCharacterValue u y si ↔ RingHomTwistCondition D u y ((si : D.k →+* D.k).comp D.io) := Iff.rfl

theorem lin {u : D.Om} {y : D.A} {s : D.k0 →+* D.k} (h : RingHomTwistCondition D u y s) (c : D.k0)
    (x : D.Omˣ) (y' : D.Aˣ) (hx : (x : D.Om) = u - c) (hy : (y' : D.A) = y - s c) :
    D.ka x = D.br y' := by
  apply h.2 (algebraMap D.k0[X] (RatFunc D.k0) (X - C c)) x y'
  · rw [hx, RatFunc.eval_algebraMap]; simp
  · rw [hy, RatFunc.eval_algebraMap]; simp

theorem ratio {a b : D.Aˣ} (hab : D.br a = D.br b) : ∃ t : D.k, (a : D.A) = t * b := by
  have h1 : D.br (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
  refine ⟨⟨_, (D.kernelCondition _).mp h1⟩, ?_⟩
  simp

theorem eq_zero_and_eq_zero_of_mul_add_eq_zero_of_notMem {y : D.A} (hy : y ∉ D.k) {a b : D.A} (ha : a ∈ D.k) (hb : b ∈ D.k)
    (h : a * y + b = 0) : a = 0 ∧ b = 0 := by
  by_cases h0 : a = 0
  · subst h0; simpa using h
  · exfalso
    apply hy
    have : y = -b / a := by field_simp; linear_combination h
    rw [this]; exact D.k.div_mem (D.k.neg_mem hb) ha

theorem nz {y : D.A} (hy : y ∉ D.k) (t : D.k) : y - (t : D.A) ≠ 0 := fun h =>
  hy (by rw [sub_eq_zero.mp h]; exact t.2)

theorem core {y y' : D.A} (hy : y ∉ D.k) (hy' : y' ∉ D.k) (s s' : D.k0 →+* D.k)
    (H : ∀ c : D.k0, D.br (Units.mk0 _ (nz D hy (s c))) = D.br (Units.mk0 _ (nz D hy' (s' c)))) :
    y = y' ∧ s = s' := by
  have key : ∀ c, ∃ t : D.k, y - (s c : D.A) = t * (y' - s' c) := fun c => by
    obtain ⟨t, ht⟩ := ratio D (H c); exact ⟨t, by simpa using ht⟩
  obtain ⟨t0, h0⟩ := key 0
  obtain ⟨t1, h1⟩ := key 1
  simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one, sub_zero] at h0 h1
  have e1 : ((t0 : D.A) - t1) * y' + (t1 - 1) = 0 := by rw [h0] at h1; linear_combination h1
  obtain ⟨a1, a2⟩ := eq_zero_and_eq_zero_of_mul_add_eq_zero_of_notMem D hy' (D.k.sub_mem t0.2 t1.2) (D.k.sub_mem t1.2 D.k.one_mem) e1
  have ht1 : (t1 : D.A) = 1 := sub_eq_zero.mp a2
  have ht0 : (t0 : D.A) = 1 := by rw [sub_eq_zero.mp a1, ht1]
  have hyy : y = y' := by rw [h0, ht0, one_mul]
  refine ⟨hyy, RingHom.ext fun c => Subtype.ext ?_⟩
  obtain ⟨t, ht⟩ := key c
  rw [← hyy] at ht
  have e2 : (1 - (t : D.A)) * y + ((t : D.A) * s' c - s c) = 0 := by linear_combination ht
  obtain ⟨b1, b2⟩ := eq_zero_and_eq_zero_of_mul_add_eq_zero_of_notMem D hy (D.k.sub_mem D.k.one_mem t.2)
    (D.k.sub_mem (D.k.mul_mem t.2 (s' c).2) (s c).2) e2
  have ht' : (t : D.A) = 1 := (sub_eq_zero.mp b1).symm
  rw [ht', one_mul] at b2
  exact (sub_eq_zero.mp b2).symm

theorem eval2_ne_zero_of_notMem_subfield {u : D.Om} (hu : u ∉ D.k0) :
    ∀ p : D.k0[X], p ≠ 0 → p.eval₂ D.k0.subtype u ≠ 0 := by
  intro p hp
  simpa using RatFuncEvalTranscendental₂.eval₂_ne_zero D.k0 (RingHom.id _)
    (RatFuncEvalTranscendental₂.trans_of_closed D.k0 D.k0_closed hu) hp

theorem ratFunc_eval_notMem_subfield {u : D.Om} (hu : u ∉ D.k0) (h : RatFunc D.k0) (hh : ∀ c, h ≠ RatFunc.C c) :
    RatFunc.eval D.k0.subtype u h ∉ D.k0 := by
  simpa using RatFuncEvalTranscendental₂.eval_not_mem D.k0 (RingHom.id _)
    (RatFuncEvalTranscendental₂.trans_of_closed D.k0 D.k0_closed hu) h hh

theorem nzA {y : D.A} (hy : y ∉ D.k) (s : D.k0 →+* D.k) :
    ∀ p : D.k0[X], p ≠ 0 → p.eval₂ (D.k.subtype.comp s) y ≠ 0 := fun _ hp =>
  RatFuncEvalTranscendental₂.eval₂_ne_zero D.k s (RatFuncEvalTranscendental₂.trans_of_closed D.k D.k_closed hy) hp

theorem nmA {y : D.A} (hy : y ∉ D.k) (s : D.k0 →+* D.k) (h : RatFunc D.k0)
    (hh : ∀ c, h ≠ RatFunc.C c) : RatFunc.eval (D.k.subtype.comp s) y h ∉ D.k :=
  RatFuncEvalTranscendental₂.eval_not_mem D.k s (RatFuncEvalTranscendental₂.trans_of_closed D.k D.k_closed hy) h hh

theorem comp {u : D.Om} {y : D.A} {s : D.k0 →+* D.k} (hu : u ∉ D.k0) (H : RingHomTwistCondition D u y s)
    (h : RatFunc D.k0) (hh : ∀ c, h ≠ RatFunc.C c) :
    RatFunc.eval D.k0.subtype u h ∉ D.k0 ∧
      RingHomTwistCondition D (RatFunc.eval D.k0.subtype u h) (RatFunc.eval (D.k.subtype.comp s) y h) s := by
  have hs : ∀ p : D.k0[X], p ≠ 0 → p.eval₂ RatFunc.C h ≠ 0 :=
    RatFuncEvalTranscendental₂.sub_hyp D.k0 D.k0_closed (RingHom.id _) hu h hh
  refine ⟨ratFunc_eval_notMem_subfield D hu h hh, nmA D H.1 s h hh, fun h' x y' hx hy => ?_⟩
  apply H.2 (RatFuncEvalTranscendental₂.lift RatFunc.C h hs h') x y'
  · rw [hx, RatFuncEvalTranscendental₂.eval_comp _ u (eval2_ne_zero_of_notMem_subfield D hu) h hs (eval2_ne_zero_of_notMem_subfield D (ratFunc_eval_notMem_subfield D hu h hh)) h']
  · rw [hy, RatFuncEvalTranscendental₂.eval_comp _ y (nzA D H.1 s) h hs (nzA D (nmA D H.1 s h hh) s) h']

end PadicSections.G.TwistComposition₂
