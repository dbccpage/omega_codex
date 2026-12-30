import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace IdempotentCornerMaps

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def IsWordEndomorphismFamily (Md : Model W p Sg) (Sl : Set Sg) (B : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) : Prop :=
  ∀ κ₀, ∃ u : List Sg, u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ ∀ κ ≤ κ₀, ∀ x : Md.L κ,
    (B κ x : Md.A κ) = Md.ModelWordOperator κ u x

def cornerMap (Md : Model W p Sg) (κ : ℕ) (e g e' : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) :
    LinearMap.range e' →ₗ[PowerQuotientRing W p κ] LinearMap.range e :=
  ((e * g).codRestrict (LinearMap.range e) (fun x => LinearMap.mem_range_self e (g x))) ∘ₗ
    (LinearMap.range e').subtype

def S0 : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (Md : Model W p Sg), Md.IsNonemptyWordModel →
    (∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ)) → ∀ Sl : Set Sg,
    (∀ B B', IsWordEndomorphismFamily Md Sl B → IsWordEndomorphismFamily Md Sl B' → IsWordEndomorphismFamily Md Sl (fun κ => B κ * B' κ)) ∧
    ∀ u : List Sg, u ≠ [] → (∀ d ∈ u, d ∈ Sl) → ∃ e, IsWordEndomorphismFamily Md Sl e ∧ ∀ κ, e κ * e κ = e κ ∧
      (LinearMap.range (e κ)).map (Md.L κ).subtype = StabOn (Md.ModelWordOperator κ u) (Md.L κ)

def S1 : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (Md : Model W p Sg), Md.IsNonemptyWordModel →
    (∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ) ∧ IsLocalRing (PowerQuotientRing W p κ)) → ∀ Sl : Set Sg,
    ∀ e, IsWordEndomorphismFamily Md Sl e → (∀ κ, e κ * e κ = e κ) →
    ∃ (rh : ℕ) (b : ∀ κ, Module.Basis (Fin rh) (PowerQuotientRing W p κ) (LinearMap.range (e κ))),
      ∀ κ i, Md.ps κ ((b (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b κ i : Md.L κ) : Md.A κ)

def S2 : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (Md : Model W p Sg), Md.IsNonemptyWordModel →
    (∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ) ∧ IsLocalRing (PowerQuotientRing W p κ)) →
    IsAdicComplete (Ideal.span {p}) W → ∀ Sl : Set Sg,
    ∀ e e' g, IsWordEndomorphismFamily Md Sl e → IsWordEndomorphismFamily Md Sl e' → IsWordEndomorphismFamily Md Sl g → (∀ κ, e κ * e κ = e κ) →
    (∀ κ, e' κ * e' κ = e' κ) →
    ∀ (rh rh' : ℕ) (b : ∀ κ, Module.Basis (Fin rh) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))
      (b' : ∀ κ, Module.Basis (Fin rh') (PowerQuotientRing W p κ) (LinearMap.range (e' κ))),
    (∀ κ i, Md.ps κ ((b (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b κ i : Md.L κ) : Md.A κ)) →
    (∀ κ i, Md.ps κ ((b' (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b' κ i : Md.L κ) : Md.A κ)) →
    ∃ R : Matrix (Fin rh) (Fin rh') W, ∀ κ,
      LinearMap.toMatrix (b' κ) (b κ) (cornerMap Md κ (e κ) (g κ) (e' κ)) =
        R.map (Ideal.Quotient.mk (Ideal.span {p ^ κ}))

def CornerTraceEqMatrixTrace : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (Md : Model W p Sg), Md.IsNonemptyWordModel →
    ∀ κ, 1 ≤ κ → IsLocalRing (PowerQuotientRing W p κ) → ∀ (e g : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ), e * e = e →
    ∀ (rh : ℕ) (b : Module.Basis (Fin rh) (PowerQuotientRing W p κ) (LinearMap.range e)),
      LinearMap.trace (PowerQuotientRing W p κ) (Md.L κ) (e * g * e) =
        (LinearMap.toMatrix b b (cornerMap Md κ e g e)).trace

def S3 : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (Md : Model W p Sg), Md.IsNonemptyWordModel →
    (∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ)) → ∀ (u : List Sg), u ≠ [] → ∀ κ, 1 ≤ κ →
    (∃ m, ∀ x ∈ Md.L κ, (Md.ModelWordOperator κ u ^ m) x = 0) → ∃ m, ∀ x ∈ Md.L 1, (Md.ModelWordOperator 1 u ^ m) x = 0

end IdempotentCornerMaps
end G
end PadicSections
