import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ParameterTransfer
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

section emb
open scoped Classical
variable {k : Fld} [NumberField k] [IsCMField k]

theorem fiber_eq (w : InfinitePlace k) :
    (Finset.univ.filter fun τ : k →+* ℂ => InfinitePlace.mk τ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  conv_lhs => rw [← InfinitePlace.mk_embedding w, InfinitePlace.mk_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [← h, ComplexEmbedding.conjugate, star_star]
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [h, ComplexEmbedding.conjugate, star_star]

theorem emb_ne (w : InfinitePlace k) : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := by
  intro h
  have hc : w.IsComplex := IsTotallyComplex.isComplex w
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff] at hc
  exact hc h.symm

theorem prod_emb {M : Type} [CommMonoid M] (g : (k →+* ℂ) → M) :
    ∏ τ, g τ = ∏ w : InfinitePlace k, (g w.embedding * g (ComplexEmbedding.conjugate w.embedding)) := by
  rw [← Finset.prod_fiberwise Finset.univ (fun τ : k →+* ℂ => InfinitePlace.mk τ) g]
  apply Finset.prod_congr rfl
  intro w _
  rw [fiber_eq w, Finset.prod_pair (emb_ne w)]

theorem sum_emb {M : Type} [AddCommMonoid M] (g : (k →+* ℂ) → M) :
    ∑ τ, g τ = ∑ w : InfinitePlace k, (g w.embedding + g (ComplexEmbedding.conjugate w.embedding)) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun τ : k →+* ℂ => InfinitePlace.mk τ) g]
  apply Finset.sum_congr rfl
  intro w _
  rw [fiber_eq w, Finset.sum_pair (emb_ne w)]
end emb
end ArtinGaloisProofs.a12_wt
