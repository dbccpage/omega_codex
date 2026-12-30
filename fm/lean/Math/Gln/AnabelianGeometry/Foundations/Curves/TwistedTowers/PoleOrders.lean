import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.RiemannRochSpaces

noncomputable section

namespace PadicSections.G.PoleOrderTransport

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv PadicSections.G.RiemannRochSpaceTransport

theorem injOn_iff {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (c : F → F)
    (hadd : ∀ a b, c (a + b) = c a + c b) (S : Submodule Ω F) (E : F → Prop)
    (hker : ∀ h, c h = 0 ↔ E h) : Set.InjOn c S ↔ ∀ h ∈ S, E h → h = 0 := by
  have c0 : c 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this
    exact left_eq_add.mp this
  constructor
  · intro H h hh hE
    exact H hh S.zero_mem (by rw [(hker h).2 hE, c0])
  · intro H a ha b hb hab
    have h1 : c (a - b) = 0 := by
      have := hadd (a - b) b
      rw [sub_add_cancel, hab] at this
      exact add_eq_right.mp this.symm
    exact sub_eq_zero.mp (H _ (S.sub_mem ha hb) ((hker _).1 h1))

theorem aux {G : Type} [LinearOrderedCommGroupWithZero G] (s x : G) (hs : s ≠ 0) (m q r : ℤ)
    (hr : m + q = r) : x ≤ s ^ q ↔ s ^ m * x ≤ s ^ r := by
  constructor
  · intro H
    calc s ^ m * x = x * s ^ m := mul_comm _ _
      _ ≤ s ^ q * s ^ m := mul_le_mul_left H _
      _ = s ^ r := by rw [← zpow_add₀ hs, ← hr, add_comm]
  · intro H
    have H2 := mul_le_mul_left H (s ^ m)⁻¹
    rw [mul_comm (s ^ m) x, mul_inv_cancel_right₀ (zpow_ne_zero _ hs), ← zpow_neg, ← zpow_add₀ hs] at H2
    convert H2 using 2; omega

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C C₁ : Cv k Ω}
  (Θ : C.F ≃+* C₁.F) (τ : Ω ≃+* Ω) (hΘ : ∀ ω, Θ (algebraMap Ω C.F ω) = algebraMap Ω C₁.F (τ ω))
  (Δ : CoordinateDerivation₂ C) (Δ₁ : CoordinateDerivation₂ C₁) (u : C₁.F) (hu : u ≠ 0) (hrel : ∀ h, Δ₁.dr (Θ h) = u * Θ (Δ.dr h))

include hu hrel in
theorem pole_order_bound_twist_iff (V : C.CurvePlace₂) (t : C.F) (ht : IsUnif V t) (h : C.F) (n : ℤ) :
    V.1.valuation h ≤ V.1.valuation t ^ (-(Δ.K₀ V + n)) ↔
      (hq Θ τ hΘ V).1.valuation (u * Θ h) ≤
        (hq Θ τ hΘ V).1.valuation (Θ t) ^ (-(Δ₁.K₀ (hq Θ τ hΘ V) + n)) := by
  have hs : IsUnif (hq Θ τ hΘ V) (Θ t) := (unif_iff Θ τ hΘ V t).1 ht
  have h1 : (hq Θ τ hΘ V).1.valuation (Δ₁.dr (Θ t)) =
      (hq Θ τ hΘ V).1.valuation (Θ t) ^ (-Δ₁.K₀ (hq Θ τ hΘ V)) := Δ₁.hK _ _ hs
  have h2 : (hq Θ τ hΘ V).1.valuation (Θ (Δ.dr t)) =
      (hq Θ τ hΘ V).1.valuation (Θ t) ^ (-Δ.K₀ V) := by
    rw [hq_val_eq_comap, comap_symm_valuation_eq_zpow_iff]; simpa using Δ.hK V t ht
  have hs0 : (hq Θ τ hΘ V).1.valuation (Θ t) ≠ 0 := Voc_unif_ne_zero _ hs
  have hu0 : (hq Θ τ hΘ V).1.valuation u ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact hu
  rw [hrel, map_mul, h2] at h1
  have hvu : (hq Θ τ hΘ V).1.valuation u =
      (hq Θ τ hΘ V).1.valuation (Θ t) ^ (Δ.K₀ V - Δ₁.K₀ (hq Θ τ hΘ V)) := by
    have h3 : (hq Θ τ hΘ V).1.valuation u = (hq Θ τ hΘ V).1.valuation (Θ t) ^ (-Δ₁.K₀ (hq Θ τ hΘ V)) *
        ((hq Θ τ hΘ V).1.valuation (Θ t) ^ (-Δ.K₀ V))⁻¹ := by
      rw [← h1, mul_inv_cancel_right₀ (zpow_ne_zero _ hs0)]
    rw [h3, ← zpow_neg, ← zpow_add₀ hs0]; congr 1; ring
  have e1 : V.1.valuation h ≤ V.1.valuation t ^ (-(Δ.K₀ V + n)) ↔
      (hq Θ τ hΘ V).1.valuation (Θ h) ≤
        (hq Θ τ hΘ V).1.valuation (Θ t) ^ (-(Δ.K₀ V + n)) := by
    rw [hq_val_eq_comap, comap_symm_valuation_le_zpow_iff]; simp
  rw [e1, map_mul, hvu]
  exact aux _ _ hs0 _ _ _ (by ring)

end PadicSections.G.PoleOrderTransport
