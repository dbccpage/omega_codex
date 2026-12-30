import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.CompatibleBases
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords

noncomputable section

namespace PadicSections
namespace G
namespace IdempotentBasisDescent

open TruncatedWittModel IdempotentCornerMaps WordOperatorAppend

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem idem_basis (h0 : S0) (Md : Model W p Sg) (hA : Md.IsNonemptyWordModel)
    (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ) ∧ IsLocalRing (PowerQuotientRing W p κ))
    (Sl : Set Sg) (u : List Sg) (hu : u ≠ []) (huS : ∀ d ∈ u, d ∈ Sl) (r : ℕ)
    (hr : Module.finrank (PowerQuotientRing W p 1) (StabOn (Md.ModelWordOperator 1 u) (Md.L 1)) = r) :
    ∃ e, IsWordEndomorphismFamily Md Sl e ∧ (∀ κ, e κ * e κ = e κ ∧
        (LinearMap.range (e κ)).map (Md.L κ).subtype = StabOn (Md.ModelWordOperator κ u) (Md.L κ)) ∧
      ∃ b : ∀ κ, Module.Basis (Fin r) (PowerQuotientRing W p κ) (LinearMap.range (e κ)),
        ∀ κ i, Md.ps κ ((b (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b κ i : Md.L κ) : Md.A κ) := by
  obtain ⟨e, hF, he⟩ := (h0 W p Sg Md hA (fun κ hκ => (hfl κ hκ).1) Sl).2 u hu huS
  obtain ⟨rh, b, hb⟩ := CompatibleBases.s1_holds W p Sg Md hA hfl Sl e hF (fun κ => (he κ).1)
  haveI : IsLocalRing (PowerQuotientRing W p 1) := (hfl 1 le_rfl).2
  have h1 : Module.finrank (PowerQuotientRing W p 1) (LinearMap.range (e 1)) = rh := by
    rw [Module.finrank_eq_card_basis (b 1), Fintype.card_fin]
  have h2 : Module.finrank (PowerQuotientRing W p 1) (LinearMap.range (e 1)) = r := by
    rw [← hr, ← (he 1).2]
    exact (Submodule.equivMapOfInjective _ (Md.L 1).injective_subtype _).finrank_eq
  obtain rfl : rh = r := h1.symm.trans h2
  exact ⟨e, hF, he, b, hb⟩

theorem down_b (Md : Model W p Sg) {r : ℕ} (e : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
    (b : ∀ κ, Module.Basis (Fin r) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))
    (hb : ∀ κ i, Md.ps κ ((b (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b κ i : Md.L κ) : Md.A κ)) :
    ∀ n i, down Md n ((b (n + 1) i : Md.L (n + 1)) : Md.A (n + 1)) = ((b 1 i : Md.L 1) : Md.A 1) := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; rw [down_succ, hb (n + 1) i, ih]

end IdempotentBasisDescent
end G
end PadicSections
