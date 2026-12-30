import Mathlib

namespace PadicSections.G

structure FreeP3Datum where
  Om : Type
  A : Type
  [fOm : Field Om]
  [fA : Field A]
  k0 : Subfield Om
  k : Subfield A
  k0_closed : ∀ x : Om, IsIntegral k0 x → x ∈ k0
  k0_infinite : Infinite k0
  k_closed : ∀ y : A, IsIntegral k y → y ∈ k
  io : k0 →+* k
  DD : Type
  [gDD : AddCommGroup DD]
  AddGroupTorsionFree : ∀ (n : ℕ) (d : DD), n ≠ 0 → n • d = 0 → d = 0
  ka : Omˣ →* Multiplicative DD
  br : Aˣ →* Multiplicative DD
  kernelCondition : ∀ y : Aˣ, br y = 1 ↔ (y : A) ∈ k
  GG : Set Om
  ElementSetNonempty : GG.Nonempty
  off_set_aux : ∀ u ∈ GG, u ∉ k0
  g : Om → A
  g_off : ∀ u ∈ GG, g u ∉ k

attribute [instance] FreeP3Datum.fOm FreeP3Datum.fA FreeP3Datum.gDD

namespace FreeP3Datum

variable (D : FreeP3Datum)

noncomputable def ratFuncEvalAt (h : RatFunc D.k0) (u : D.Om) : D.Om := RatFunc.eval (D.k0.subtype) u h

noncomputable def evA (h : RatFunc D.k0) (y : D.A) : D.A :=
  RatFunc.eval ((D.k.subtype).comp D.io) y h

structure Hyp : Prop where
  ratFunc_apply_mem_and_compatible : ∀ u ∈ D.GG, ∀ h : RatFunc D.k0, (∀ c : D.k0, h ≠ RatFunc.C c) →
    D.ratFuncEvalAt h u ∈ D.GG ∧ D.g (D.ratFuncEvalAt h u) = D.evA h (D.g u)
  class_ratFunc_apply_eq : ∀ u ∈ D.GG, ∀ h : RatFunc D.k0, ∀ (x : D.Omˣ) (y : D.Aˣ),
    (x : D.Om) = D.ratFuncEvalAt h u → (y : D.A) = D.evA h (D.g u) → D.ka x = D.br y
  p0 : ∀ z w : D.Omˣ, (z : D.Om) ∉ D.GG → D.ka z ≠ 1 → (w : D.Om) = z - 1 →
    D.ka w = 1 ∨ D.ka w = D.ka z
  indep : ∀ u₁ ∈ D.GG, ∀ u₂ ∈ D.GG,
    LinearIndependent D.k ![(1 : D.A), D.g u₁, D.g u₂] →
      u₁ - u₂ ∈ D.GG ∧ D.g (u₁ - u₂) = D.g u₁ - D.g u₂ ∧
      u₁ / u₂ ∈ D.GG ∧ D.g (u₁ / u₂) = D.g u₁ / D.g u₂

end FreeP3Datum

def FreeP3 : Prop :=
  ∀ D : FreeP3Datum, D.Hyp →
    ∃ (RR : ValuationSubring D.Om) (pi : RR →+* D.A),
      (∀ x : RR, pi x ≠ 0 → IsUnit x) ∧
      (∀ x : RR, ∃ y ∈ D.GG, ∃ y' ∈ D.GG, (x : D.Om) = y - y') ∧
      (∀ u ∈ D.GG, ∃ hu : u ∈ RR, pi ⟨u, hu⟩ = D.g u) ∧
      (∀ c : D.k0, ∃ hc : (c : D.Om) ∈ RR, pi ⟨c, hc⟩ = (D.io c : D.A))

end PadicSections.G
