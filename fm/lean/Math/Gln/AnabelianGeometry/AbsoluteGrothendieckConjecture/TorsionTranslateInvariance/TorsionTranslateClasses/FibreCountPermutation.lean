import Mathlib

namespace AbsoluteGrothendieck.W72.U
noncomputable section

open Classical in
theorem exists_perm_of_fibre_card_eq {S : Type*} (E : Setoid S) {R : ℕ} (f g : Fin R → S)
    (hf : ∀ j, (Finset.univ.filter fun i => E (f j) (f i)).card = (Finset.univ.filter fun i => E (f j) (g i)).card)
    (hg : ∀ j, (Finset.univ.filter fun i => E (g j) (f i)).card = (Finset.univ.filter fun i => E (g j) (g i)).card) :
    ∃ σ : Equiv.Perm (Fin R), ∀ i, E (f i) (g (σ i)) := by
  let F : Fin R → Quotient E := fun i => Quotient.mk E (f i)
  let G : Fin R → Quotient E := fun i => Quotient.mk E (g i)
  have key : ∀ q : Quotient E, Fintype.card {i // F i = q} = Fintype.card {i // G i = q} := by
    intro q
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases h1 : ∃ j, F j = q
    · obtain ⟨j, rfl⟩ := h1
      have e1 : (Finset.univ.filter fun i => F i = F j) = Finset.univ.filter fun i => E (f j) (f i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Quotient.eq]
        exact ⟨fun h => E.symm h, fun h => E.symm h⟩
      have e2 : (Finset.univ.filter fun i => G i = F j) = Finset.univ.filter fun i => E (f j) (g i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, G, Quotient.eq]
        exact ⟨fun h => E.symm h, fun h => E.symm h⟩
      rw [e1, e2, hf j]
    · by_cases h2 : ∃ j, G j = q
      · obtain ⟨j, rfl⟩ := h2
        have e1 : (Finset.univ.filter fun i => F i = G j) = Finset.univ.filter fun i => E (g j) (f i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, G, Quotient.eq]
          exact ⟨fun h => E.symm h, fun h => E.symm h⟩
        have e2 : (Finset.univ.filter fun i => G i = G j) = Finset.univ.filter fun i => E (g j) (g i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, Quotient.eq]
          exact ⟨fun h => E.symm h, fun h => E.symm h⟩
        rw [e1, e2, hg j]
      · push Not at h1 h2
        have e1 : (Finset.univ.filter fun i => F i = q) = ∅ := by
          ext i; simp [h1 i]
        have e2 : (Finset.univ.filter fun i => G i = q) = ∅ := by
          ext i; simp [h2 i]
        rw [e1, e2]
  let e : (Σ q : Quotient E, {i // F i = q}) ≃ (Σ q : Quotient E, {i // G i = q}) :=
    Equiv.sigmaCongrRight fun q => Fintype.equivOfCardEq (key q)
  let σ : Equiv.Perm (Fin R) := ((Equiv.sigmaFiberEquiv F).symm.trans e).trans (Equiv.sigmaFiberEquiv G)
  refine ⟨σ, fun i => ?_⟩
  have h : G (σ i) = F i := by
    simp only [σ, Equiv.trans_apply, Equiv.sigmaFiberEquiv_apply, Equiv.sigmaFiberEquiv_symm_apply_fst, e]
    exact (Fintype.equivOfCardEq (key (F i)) ⟨i, rfl⟩).2
  exact Quotient.exact h.symm

end
end AbsoluteGrothendieck.W72.U
