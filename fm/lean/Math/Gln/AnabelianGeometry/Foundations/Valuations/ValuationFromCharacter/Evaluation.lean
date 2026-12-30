import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.Statement

namespace PadicSections.G.RatFuncEvalRingHom

open Polynomial

variable {K L : Type} [Field K] [Field L]

noncomputable def ratFuncEvalRingHom₂ (φ : K →+* L) (a : L) (H : ∀ p : K[X], p ≠ 0 → p.eval₂ φ a ≠ 0) :
    RatFunc K →+* L where
  toFun := RatFunc.eval φ a
  map_one' := RatFunc.eval_one φ a
  map_zero' := RatFunc.eval_zero φ a
  map_add' x y := RatFunc.eval_add φ a (H _ (RatFunc.denom_ne_zero x)) (H _ (RatFunc.denom_ne_zero y))
  map_mul' x y := RatFunc.eval_mul φ a (H _ (RatFunc.denom_ne_zero x)) (H _ (RatFunc.denom_ne_zero y))

theorem ratFuncEvalRingHom_apply (φ : K →+* L) (a : L) (H : ∀ p : K[X], p ≠ 0 → p.eval₂ φ a ≠ 0) (h : RatFunc K) :
    ratFuncEvalRingHom₂ φ a H h = RatFunc.eval φ a h := rfl

end PadicSections.G.RatFuncEvalRingHom

namespace PadicSections.G.FreeP3Datum

open Polynomial

variable (D : FreeP3Datum)

theorem eval_ne_zero_of_mem_generic {u : D.Om} (hu : u ∈ D.GG) : ∀ p : D.k0[X], p ≠ 0 → p.eval₂ D.k0.subtype u ≠ 0 := by
  intro p hp h0
  apply D.off_set_aux u hu
  apply D.k0_closed u
  apply IsAlgebraic.isIntegral
  exact ⟨p, hp, h0⟩

theorem eval_comp_ne_zero_of_notMem {y : D.A} (hy : y ∉ D.k) : ∀ p : D.k0[X], p ≠ 0 →
    p.eval₂ ((D.k.subtype).comp D.io) y ≠ 0 := by
  intro p hp h0
  apply hy
  apply D.k_closed y
  apply IsAlgebraic.isIntegral
  refine ⟨p.map D.io, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff D.io.injective).mpr hp
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0

theorem eval_image_ne_zero_of_mem_generic {u : D.Om} (hu : u ∈ D.GG) : ∀ p : D.k0[X], p ≠ 0 →
    p.eval₂ ((D.k.subtype).comp D.io) (D.g u) ≠ 0 := D.eval_comp_ne_zero_of_notMem (D.g_off u hu)

noncomputable def eO {u : D.Om} (hu : u ∈ D.GG) : RatFunc D.k0 →+* D.Om :=
  PadicSections.G.RatFuncEvalRingHom.ratFuncEvalRingHom₂ D.k0.subtype u (D.eval_ne_zero_of_mem_generic hu)

noncomputable def eA {u : D.Om} (hu : u ∈ D.GG) : RatFunc D.k0 →+* D.A :=
  PadicSections.G.RatFuncEvalRingHom.ratFuncEvalRingHom₂ ((D.k.subtype).comp D.io) (D.g u) (D.eval_image_ne_zero_of_mem_generic hu)

theorem eO_eq_ratFuncEvalAt {u : D.Om} (hu : u ∈ D.GG) (h : RatFunc D.k0) : D.eO hu h = D.ratFuncEvalAt h u := rfl
theorem eA_eq_evA {u : D.Om} (hu : u ∈ D.GG) (h : RatFunc D.k0) : D.eA hu h = D.evA h (D.g u) := rfl

@[simp] theorem eO_ratFunc_C {u : D.Om} (hu : u ∈ D.GG) (c : D.k0) : D.eO hu (RatFunc.C c) = c := by
  simp [eO, PadicSections.G.RatFuncEvalRingHom.ratFuncEvalRingHom_apply]
@[simp] theorem targetEval_C {u : D.Om} (hu : u ∈ D.GG) (c : D.k0) : D.eA hu (RatFunc.C c) = (D.io c : D.A) := by
  simp [eA, PadicSections.G.RatFuncEvalRingHom.ratFuncEvalRingHom_apply]
@[simp] theorem eO_ratFunc_X {u : D.Om} (hu : u ∈ D.GG) : D.eO hu RatFunc.X = u := by
  simp [eO, PadicSections.G.RatFuncEvalRingHom.ratFuncEvalRingHom_apply]
@[simp] theorem targetEval_X {u : D.Om} (hu : u ∈ D.GG) : D.eA hu RatFunc.X = D.g u := by
  simp [eA, PadicSections.G.RatFuncEvalRingHom.ratFuncEvalRingHom_apply]

end PadicSections.G.FreeP3Datum
