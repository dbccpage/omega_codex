import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Reduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def BihomPrimeAtPlace : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (Red : (Fin 3 → k) → Prop) (De : MvPolynomial (Fin 3) k)
    (Si : (Fin 3 → k) → (Fin 3 → k) → Prop) (HHb : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k))
    (evb : MvPolynomial (Fin 3) k) (La : MvPolynomial (Fin 3 ⊕ Fin 3) k),
    (∀ s, MvPolynomial.eval s De ≠ 0 → Red s) →
    (∃ T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k), (∀ h ∈ T, IsBihomogeneousForm h) ∧
      ∀ s s', Red s → Red s' → (Si s s' ↔ ∀ h ∈ T, MvPolynomial.eval (Sum.elim s s') h = 0)) →
    (∀ s s', Red s → Red s' → MvPolynomial.eval s evb ≠ 0 →
      (Si s s' ↔ ∀ h ∈ HHb, MvPolynomial.eval (Sum.elim s s') h = 0)) →
    (∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) k, IsBihomogeneousForm H → Irreducible H →
      ¬ H ∣ MvPolynomial.rename Sum.inl De * MvPolynomial.rename Sum.inr De →
      ¬ ∀ s s', Red s → Red s' → MvPolynomial.eval (Sum.elim s s') H = 0 → Si s s') →
    IsBihomogeneousForm La → Irreducible La →
    ¬ La ∣ MvPolynomial.rename Sum.inl De * MvPolynomial.rename Sum.inr De *
      MvPolynomial.rename Sum.inl evb →
    (∀ h ∈ HHb, La ∣ h) → False

def E2Spec : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D → ∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) K₁, Prime H →
      ¬ H ∣ NetDenominatorProduct D → (∀ h ∈ D.HH, H ∣ h) → (∃ h ∈ D.HH, h ≠ 0) →
      ∃ P : HPlace k K₁, (∀ s, D.Red s → ¬ D.Si P s s) ∧ NoBihomPrimeOnNet D P ∧
        (∀ s s', D.Red s → D.Red s' → MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 →
          (D.Si P s s' ↔ ∀ h ∈ D.RegularFormsAtPlace P, MvPolynomial.eval (Sum.elim s s') (D.red P h) = 0)) ∧
        ∃ La : MvPolynomial (Fin 3 ⊕ Fin 3) k, IsBihomogeneousForm La ∧ Irreducible La ∧
          ¬ La ∣ MvPolynomial.rename Sum.inl D.De * MvPolynomial.rename Sum.inr D.De *
            MvPolynomial.rename Sum.inl (D.reducedPolynomial P) ∧
          ∀ h ∈ D.RegularFormsAtPlace P, La ∣ D.red P h

def E2SomeNe : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D → ∃ h ∈ D.HH, h ≠ 0

theorem e2Deep_of (hN : E2SomeNe) (hA : BihomPrimeAtPlace) (hS : E2Spec) : E2Deep := by
  intro k K₁ _ _ _ _ hF D hy H hH hnd hall
  obtain ⟨P, -, hnet, hcut, La, hLb, hLi, hLd, hLh⟩ :=
    hS k K₁ hF D hy H hH hnd hall (hN k K₁ hF D hy)
  refine hA k D.Red D.De (D.Si P) (D.red P '' D.RegularFormsAtPlace P) (D.reducedPolynomial P) La hy.red_of_eval_ne_zero (hy.closed P)
    (fun s s' hs hs' he => ?_) hnet hLb hLi hLd ?_
  · rw [hcut s s' hs hs' he]
    simp
  · rintro _ ⟨h, hh, rfl⟩
    exact hLh h hh

end G
end PadicSections

end
