import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.IndependentSubfamily

theorem pick {F E : Type} [Field F] [Field E] [Algebra F E] {N h : ℕ} (r : Fin N → E)
    {ι : Type} [Fintype ι] (y : ι → E) (hy : AlgebraicIndependent F y) (hcard : Fintype.card ι = h)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin F (Set.range r)) (y i)) :
    ∃ κ : Fin h → Fin N, AlgebraicIndependent F (r ∘ κ) := by
  let M := AlgebraicIndependent.matroid F E
  obtain ⟨J, hJ⟩ := M.exists_isBasis (Set.range r) (by simp [M])
  have hI : M.Indep (Set.range y) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hy.to_subtype_range
  have hIcl : Set.range y ⊆ M.closure (Set.range r) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact halg i
  have h1 := hI.encard_le_eRk_of_subset hIcl
  rw [Matroid.eRk_closure_eq, ← hJ.encard_eq_eRk] at h1
  have hJf : J.Finite := (Set.finite_range r).subset hJ.subset
  have hIf : (Set.range y).Finite := Set.finite_range y
  rw [← hJf.cast_ncard_eq, ← hIf.cast_ncard_eq, Nat.cast_le, Set.ncard_range_of_injective hy.injective,
    Nat.card_eq_fintype_card, hcard] at h1
  have : Finite J := hJf.to_subtype
  have hle : h ≤ Nat.card J := by rw [Nat.card_coe_set_eq]; exact h1
  let emb : Fin h ↪ J := (Fin.castLEEmb hle).trans (Finite.equivFin J).symm.toEmbedding
  have hJind : AlgebraicIndependent F ((↑) : J → E) := (AlgebraicIndependent.matroid_isBasis_iff.1 hJ).1
  have hz := hJind.comp emb emb.injective
  have hmem : ∀ i, ((emb i : J) : E) ∈ Set.range r := fun i => hJ.subset (emb i).2
  choose κ hκ using hmem
  refine ⟨κ, ?_⟩
  have e : r ∘ κ = ((↑) : J → E) ∘ emb := by funext i; exact hκ i
  rw [e]; exact hz

end PadicSections.G.IndependentSubfamily
