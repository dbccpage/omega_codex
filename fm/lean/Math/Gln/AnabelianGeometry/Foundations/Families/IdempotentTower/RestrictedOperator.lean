import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.PeriodicPowers
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.FactorialPowers

noncomputable section

namespace PadicSections
namespace G
namespace RestrictedOperator

open TruncatedWittModel IdempotentCornerMaps

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem tw_foldl (X : Model W p Sg) (κ : ℕ) (v : List Sg) (B : Module.End (PowerQuotientRing W p κ) (X.A κ)) :
    v.foldl (fun B d => X.T d κ * B) B = v.foldl (fun B d => X.T d κ * B) 1 * B := by
  induction v generalizing B with
  | nil => simp
  | cons d v ih =>
    simp only [List.foldl_cons]
    rw [ih (X.T d κ * B), ih (X.T d κ * 1), mul_one, mul_assoc]

theorem tw_append (X : Model W p Sg) (κ : ℕ) (u v : List Sg) :
    X.ModelWordOperator κ (u ++ v) = X.ModelWordOperator κ v * X.ModelWordOperator κ u := by
  unfold Model.ModelWordOperator
  rw [List.foldl_append, tw_foldl]

theorem tw_maps (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ X.L κ, X.ModelWordOperator κ u x ∈ X.L κ := by
  induction u using List.reverseRecOn with
  | nil => intro x hx; simpa [Model.ModelWordOperator] using hx
  | append_singleton u d ih =>
    intro x hx
    rw [tw_append]
    have h1 : X.ModelWordOperator κ [d] = X.T d κ := by simp [Model.ModelWordOperator]
    rw [h1, Module.End.mul_apply]
    exact hA.2.1 d κ _ (ih x hx)

def ph (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) : Module.End (PowerQuotientRing W p κ) (X.L κ) :=
  (X.ModelWordOperator κ u).restrict (tw_maps X hA κ u)

theorem ph_append_eq_mul₂ (X : Model W p Sg) (hA : X.IsNonemptyWordModel) :
    ∀ κ u v, ph X hA κ (u ++ v) = ph X hA κ v * ph X hA κ u := by
  intro κ u v
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [ph, LinearMap.coe_restrict_apply, Module.End.mul_apply, tw_append]

theorem ff1_iff (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (Sl : Set Sg)
    (B : ∀ κ, Module.End (PowerQuotientRing W p κ) (X.L κ)) : IsWordEndomorphismFamily X Sl B ↔ FFa (ph X hA) Sl B := by
  constructor
  · intro h κ₀
    obtain ⟨u, hu, hS, hE⟩ := h κ₀
    exact ⟨u, hu, hS, fun κ hκ => LinearMap.ext fun x => Subtype.ext (by rw [hE κ hκ x]; rfl)⟩
  · intro h κ₀
    obtain ⟨u, hu, hS, hE⟩ := h κ₀
    exact ⟨u, hu, hS, fun κ hκ x => by rw [hE κ hκ]; rfl⟩

theorem fin_end (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (hfin : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ))
    (κ : ℕ) : Finite (Module.End (PowerQuotientRing W p κ) (X.L κ)) := by
  have : Finite (PowerQuotientRing W p κ) := by
    rcases Nat.eq_zero_or_pos κ with h0 | hpos
    · subst h0
      have : Subsingleton (PowerQuotientRing W p 0) := by
        rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
      exact Finite.of_subsingleton
    · exact hfin κ hpos
  have : Module.Finite (PowerQuotientRing W p κ) (X.L κ) := (hA.1 κ).2.1
  have : Finite (X.L κ) := Module.finite_of_finite (PowerQuotientRing W p κ)
  exact Finite.of_injective (fun f : Module.End (PowerQuotientRing W p κ) (X.L κ) => (f : X.L κ → X.L κ))
    DFunLike.coe_injective

theorem s0_holds : PadicSections.G.IdempotentCornerMaps.S0 := by
  intro W _ p Sg Md hA hfin Sl
  have := fin_end Md hA hfin
  have H := FinitePowFactorialPeriod.idempotent_periodic_powers Sg (fun κ => Module.End (PowerQuotientRing W p κ) (Md.L κ)) (ph Md hA)
    (ph_append_eq_mul₂ Md hA) Sl
  refine ⟨fun B B' hB hB' => (ff1_iff Md hA Sl _).2
    (H.2.1 B B' ((ff1_iff Md hA Sl B).1 hB) ((ff1_iff Md hA Sl B').1 hB')), ?_⟩
  intro u hu hS
  obtain ⟨e, he, hid, hpow⟩ := H.2.2.2 _ (H.1 u hu hS)
  refine ⟨e, (ff1_iff Md hA Sl e).2 he, fun κ => ⟨hid κ, ?_⟩⟩
  obtain ⟨N₀, hN₀⟩ := hpow κ
  obtain ⟨N₁, hN₁⟩ := RestrictPowFactorial.idempotent_factorial_powers W p Sg Md hA hfin u hu κ (tw_maps Md hA κ u)
  rw [hN₀ (max N₀ N₁) (le_max_left _ _)]
  exact (hN₁ (max N₀ N₁) (le_max_right _ _)).2

end RestrictedOperator
end G
end PadicSections
