import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

theorem bihomogeneous_finset_prod {k ι : Type} [Field k] {r r' : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r ⊕ Fin r') k) (hf : ∀ i ∈ s, JBiHom (f i)) :
    JBiHom (∏ i ∈ s, f i) := by
  classical
  unfold JBiHom at hf
  choose! d₁ d₂ h₁ h₂ using hf
  exact ⟨∑ i ∈ s, d₁ i, ∑ i ∈ s, d₂ i,
    IsWeightedHomogeneous.prod s f d₁ h₁, IsWeightedHomogeneous.prod s f d₂ h₂⟩

theorem bihomogeneous_zeroSet_finite_union {k ι : Type} [Field k] {r r' : ℕ} (s : Finset ι)
    (P : ι → Set (MvPolynomial (Fin r ⊕ Fin r') k)) (hP : ∀ i ∈ s, ∀ h ∈ P i, JBiHom h) :
    ∃ Q : Set (MvPolynomial (Fin r ⊕ Fin r') k), (∀ q ∈ Q, JBiHom q) ∧
      ∀ x : Fin r ⊕ Fin r' → k,
        (∀ q ∈ Q, eval x q = 0) ↔ ∃ i ∈ s, ∀ h ∈ P i, eval x h = 0 := by
  classical
  refine ⟨{q | ∃ f : ι → MvPolynomial (Fin r ⊕ Fin r') k, (∀ i ∈ s, f i ∈ P i) ∧
      q = ∏ i ∈ s, f i}, ?_, ?_⟩
  · rintro q ⟨f, hf, rfl⟩
    exact bihomogeneous_finset_prod s f fun i hi => hP i hi _ (hf i hi)
  · intro x
    constructor
    · intro h
      by_contra hne
      push Not at hne
      choose! f hf hfx using hne
      have h0 := h _ ⟨f, hf, rfl⟩
      rw [map_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, hi, hi0⟩ := h0
      exact hfx i hi hi0
    · rintro ⟨i, hi, hz⟩ q ⟨f, hf, rfl⟩
      rw [map_prod]
      exact Finset.prod_eq_zero hi (hz _ (hf i hi))

theorem bihomogeneous_zeroSet_union {k : Type} [Field k] {r r' : ℕ} (P₁ P₂ : Set (MvPolynomial (Fin r ⊕ Fin r') k))
    (h₁ : ∀ h ∈ P₁, JBiHom h) (h₂ : ∀ h ∈ P₂, JBiHom h) :
    ∃ Q : Set (MvPolynomial (Fin r ⊕ Fin r') k), (∀ q ∈ Q, JBiHom q) ∧
      ∀ x : Fin r ⊕ Fin r' → k, (∀ q ∈ Q, eval x q = 0) ↔
        ((∀ h ∈ P₁, eval x h = 0) ∨ ∀ h ∈ P₂, eval x h = 0) := by
  obtain ⟨Q, hQ, hE⟩ := bihomogeneous_zeroSet_finite_union (Finset.univ : Finset Bool) (fun b => if b then P₁ else P₂)
    (by intro b _; cases b <;> simpa)
  refine ⟨Q, hQ, fun x => ?_⟩
  rw [hE x]
  constructor
  · rintro ⟨b, -, hb⟩
    cases b
    · exact Or.inr (by simpa using hb)
    · exact Or.inl (by simpa using hb)
  · rintro (h | h)
    · exact ⟨true, Finset.mem_univ _, by simpa using h⟩
    · exact ⟨false, Finset.mem_univ _, by simpa using h⟩

end G
end PadicSections

end
