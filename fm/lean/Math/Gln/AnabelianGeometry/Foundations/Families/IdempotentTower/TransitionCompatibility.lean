import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace TransitionCompatibility

open TruncatedWittModel IdempotentCornerMaps

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem foldl_ps (Md : Model W p Sg) (κ : ℕ)
    (hT : ∀ d (x : Md.A (κ + 1)), Md.ps κ (Md.T d (κ + 1) x) = Md.T d κ (Md.ps κ x)) :
    ∀ (u : List Sg) (B : Module.End (PowerQuotientRing W p (κ + 1)) (Md.A (κ + 1)))
      (B' : Module.End (PowerQuotientRing W p κ) (Md.A κ)), (∀ x, Md.ps κ (B x) = B' (Md.ps κ x)) →
      ∀ x, Md.ps κ ((u.foldl (fun B d => Md.T d (κ + 1) * B) B) x) =
        (u.foldl (fun B d => Md.T d κ * B) B') (Md.ps κ x) := by
  intro u
  induction u with
  | nil => intro B B' h x; exact h x
  | cons d u ih =>
    intro B B' h x
    simp only [List.foldl_cons]
    apply ih
    intro y
    rw [Module.End.mul_apply, Module.End.mul_apply, hT, h]

theorem tw_ps (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) (x : Md.A (κ + 1)) :
    Md.ps κ (Md.ModelWordOperator (κ + 1) u x) = Md.ModelWordOperator κ u (Md.ps κ x) := by
  unfold Model.ModelWordOperator
  exact foldl_ps Md κ (fun d x => hAx.2.2.2.2.1 d κ x) u 1 1 (fun _ => rfl) x

end TransitionCompatibility
end G
end PadicSections

namespace PadicSections
namespace G
namespace TransitionCompatibility

open TruncatedWittModel IdempotentCornerMaps

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem transition_operator_compat (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (Sl : Set Sg)
    (B : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (hB : IsWordEndomorphismFamily Md Sl B) (κ : ℕ)
    (x : Md.L (κ + 1)) (x' : Md.L κ) (hx : Md.ps κ (x : Md.A (κ + 1)) = (x' : Md.A κ)) :
    Md.ps κ ((B (κ + 1) x : Md.L (κ + 1)) : Md.A (κ + 1)) = ((B κ x' : Md.L κ) : Md.A κ) := by
  obtain ⟨u, -, -, hu⟩ := hB (κ + 1)
  rw [hu (κ + 1) le_rfl, tw_ps Md hAx, hx, hu κ (Nat.le_succ κ)]

theorem transition_cornerMap_compat (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (Sl : Set Sg)
    (e e' g : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (he : IsWordEndomorphismFamily Md Sl e) (hg : IsWordEndomorphismFamily Md Sl g) (κ : ℕ)
    (x : LinearMap.range (e' (κ + 1))) (x' : LinearMap.range (e' κ))
    (hx : Md.ps κ (((x : Md.L (κ + 1))) : Md.A (κ + 1)) = ((x' : Md.L κ) : Md.A κ)) :
    Md.ps κ (((cornerMap Md (κ + 1) (e (κ + 1)) (g (κ + 1)) (e' (κ + 1)) x : Md.L (κ + 1))) :
        Md.A (κ + 1)) =
      ((cornerMap Md κ (e κ) (g κ) (e' κ) x' : Md.L κ) : Md.A κ) := by
  simp only [cornerMap, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.codRestrict_apply, Module.End.mul_apply]
  exact transition_operator_compat Md hAx Sl e he κ _ _ (transition_operator_compat Md hAx Sl g hg κ _ _ hx)

end TransitionCompatibility
end G
end PadicSections
