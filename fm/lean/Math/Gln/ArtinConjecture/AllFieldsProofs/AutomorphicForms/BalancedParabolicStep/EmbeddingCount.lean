import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.DegreeCountStatements
set_option autoImplicit false
noncomputable section

namespace ArtinAllFieldsLemmas.EmbeddingCountSum
open NumberField

theorem cnt_add (X Y : Multiset ℤ) (w : ℤ) (h : ∀ u ∈ X, ∀ v ∈ Y, u ≠ v) :
    Multiset.card (Multiset.filter (fun q : ℤ × ℤ => q.1 < q.2) (X ×ˢ Y)) +
      Multiset.card (Multiset.filter (fun q : ℤ × ℤ => q.1 < q.2)
        ((X.map fun u => w - u) ×ˢ (Y.map fun v => w - v))) = Multiset.card X * Multiset.card Y := by
  have e : (X.map fun u => w - u) ×ˢ (Y.map fun v => w - v) =
      (X ×ˢ Y).map fun q : ℤ × ℤ => (w - q.1, w - q.2) := by
    induction X using Multiset.induction_on with
    | empty => simp
    | cons x X ih =>
      have ih' := ih fun u hu => h u (Multiset.mem_cons_of_mem hu)
      simp [Multiset.cons_product, ih', Multiset.map_map]
  rw [e, Multiset.filter_map, Multiset.card_map]
  have e2 : Multiset.filter ((fun q : ℤ × ℤ => q.1 < q.2) ∘ fun q : ℤ × ℤ => (w - q.1, w - q.2)) (X ×ˢ Y) =
      Multiset.filter (fun q : ℤ × ℤ => ¬q.1 < q.2) (X ×ˢ Y) := by
    apply Multiset.filter_congr
    intro q hq
    obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hq
    have h3 := h _ h1 _ h2
    simp only [Function.comp_apply]
    omega
  rw [e2, ← Multiset.card_add, Multiset.filter_add_not, Multiset.card_product]

theorem card_hom (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    Fintype.card (K →+* ℂ) = 2 * InfinitePlace.nrComplexPlaces K := by
  rw [NumberField.Embeddings.card, IsTotallyComplex.finrank]

end ArtinAllFieldsLemmas.EmbeddingCountSum

theorem ArtinAllFieldsProofs.P3_11.conjugateEmbeddingCountSum_holds : ArtinAllFieldsProofs.P3_11.ConjugateEmbeddingCountSum := by
  unfold ArtinAllFieldsProofs.P3_11.ConjugateEmbeddingCountSum
  intro E _ _ a b X Y w hX hY hXc hYc hne
  set f : (E →+* ℂ) → ℕ := fun τ =>
    Multiset.card (Multiset.filter (fun q : ℤ × ℤ => q.1 < q.2) (X τ ×ˢ Y τ)) with hf
  have hinv : Function.Involutive (NumberField.ComplexEmbedding.conjugate : (E →+* ℂ) → (E →+* ℂ)) :=
    fun τ => star_involutive τ
  have hpair : ∀ τ, f τ + f (NumberField.ComplexEmbedding.conjugate τ) = a * b := by
    intro τ
    simp only [hf, hXc, hYc]
    rw [ArtinAllFieldsLemmas.EmbeddingCountSum.cnt_add _ _ w (hne τ), hX, hY]
  have hflip : ∑ τ, f (NumberField.ComplexEmbedding.conjugate τ) = ∑ τ, f τ :=
    Equiv.sum_comp hinv.toPerm f
  have hsum : ∑ τ, (f τ + f (NumberField.ComplexEmbedding.conjugate τ)) = Fintype.card (E →+* ℂ) * (a * b) := by
    simp [hpair]
  rw [Finset.sum_add_distrib, hflip, ArtinAllFieldsLemmas.EmbeddingCountSum.card_hom] at hsum
  have hd : NumberField.InfinitePlace.nrComplexPlaces E = Fintype.card (AutomorphicRepresentationsGL.CP E) := by
    unfold NumberField.InfinitePlace.nrComplexPlaces
    convert rfl
  rw [hd] at hsum
  show ∑ τ, f τ = _
  rw [Nat.mul_assoc]
  rw [Nat.mul_assoc] at hsum
  omega
