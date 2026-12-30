import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Nets.Defs
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

def E2RedAt {σ : Type} (P : HPlace k K₁) (h : MvPolynomial σ K₁) (hb : MvPolynomial σ k) : Prop :=
  ∀ d : σ →₀ ℕ, VValAt P (h.coeff d) (hb.coeff d)

variable (k K₁) in
structure E2Data where
  Red : (Fin 3 → k) → Prop
  De : MvPolynomial (Fin 3) k
  HH : Set (MvPolynomial (Fin 3 ⊕ Fin 3) K₁)
  RegularFormsAtPlace : HPlace k K₁ → Set (MvPolynomial (Fin 3 ⊕ Fin 3) K₁)
  red : HPlace k K₁ → MvPolynomial (Fin 3 ⊕ Fin 3) K₁ → MvPolynomial (Fin 3 ⊕ Fin 3) k
  ev : MvPolynomial (Fin 3) K₁
  reducedPolynomial : HPlace k K₁ → MvPolynomial (Fin 3) k
  Si : HPlace k K₁ → (Fin 3 → k) → (Fin 3 → k) → Prop

def NoBihomPrimeOnNet (D : E2Data k K₁) (P : HPlace k K₁) : Prop :=
  ∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) k, IsBihomogeneousForm H → Irreducible H →
    ¬ H ∣ MvPolynomial.rename Sum.inl D.De * MvPolynomial.rename Sum.inr D.De →
    ¬ ∀ s s', D.Red s → D.Red s' → MvPolynomial.eval (Sum.elim s s') H = 0 → D.Si P s s'

structure BihomogeneousRelationHypotheses (D : E2Data k K₁) : Prop where
  Poly_ne_zero₂ : D.De ≠ 0
  Poly_isHomogeneous : ∃ d, D.De.IsHomogeneous d
  red_of_eval_ne_zero : ∀ s, MvPolynomial.eval s D.De ≠ 0 → D.Red s
  Forms_bihom : ∀ h ∈ D.HH, IsBihomogeneousForm h
  RegularForms_subset : ∀ P, D.RegularFormsAtPlace P ⊆ D.HH
  RegularForms_reduction : ∀ P, ∀ h ∈ D.RegularFormsAtPlace P, E2RedAt P h (D.red P h)
  RegularForms_cofinite : ∀ h ∈ D.HH, {P | h ∉ D.RegularFormsAtPlace P}.Finite
  ev_lin : D.ev.IsHomogeneous 1
  evaluation_property : {P | ¬ (E2RedAt P D.ev (D.reducedPolynomial P) ∧ D.reducedPolynomial P ≠ 0)}.Finite
  closed : ∀ P, ∃ T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k), (∀ h ∈ T, IsBihomogeneousForm h) ∧
    ∀ s s', D.Red s → D.Red s' → (D.Si P s s' ↔ ∀ h ∈ T, MvPolynomial.eval (Sum.elim s s') h = 0)
  cut : {P | ¬ ∀ s s', D.Red s → D.Red s' → MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 →
    (D.Si P s s' ↔ ∀ h ∈ D.RegularFormsAtPlace P, MvPolynomial.eval (Sum.elim s s') (D.red P h) = 0)}.Finite
  net : {P | (∀ s, D.Red s → ¬ D.Si P s s) ∧ NoBihomPrimeOnNet D P}.Infinite

def ExistsCommonVanishingPoly (D : E2Data k K₁) : Prop :=
  ∃ r : MvPolynomial (Fin 3 ⊕ Fin 3) k, r ≠ 0 ∧
    {P | ¬ ∀ s s', D.Red s → D.Red s' → MvPolynomial.eval s D.De ≠ 0 →
      MvPolynomial.eval s' D.De ≠ 0 → MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 →
      D.Si P s s' → MvPolynomial.eval (Sum.elim s s') r = 0}.Finite

def E2Claim : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D → ExistsCommonVanishingPoly D

end G
end PadicSections

end
