import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.ConjugateEmbedding
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MackeyFormulaFamilies
open ArtinGalois.Par ArtinGalois.BaseChangeIntermediate ArtinGalois.Aut
open NumberField.InfinitePlace (mk)
open NumberField.ComplexEmbedding (conjugate)

def flipHom : Multiset (ℤ × ℂ) →+ Multiset (ℤ × ℂ) where
  toFun := conjugateComplexParameter
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

def resRCHom : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ Multiset (ℤ × ℂ) where
  toFun := AutomorphicRepresentationsGL.restrictRealParameterToComplex
  map_zero' := Multiset.zero_bind _
  map_add' P Q := Multiset.add_bind P Q _

theorem conjugateComplexParameter_sum {ι : Type} (s : Finset ι) (f : ι → Multiset (ℤ × ℂ)) :
    conjugateComplexParameter (∑ i ∈ s, f i) = ∑ i ∈ s, conjugateComplexParameter (f i) := map_sum flipHom f s

theorem resRealComplex_finset_sum {ι : Type} (s : Finset ι) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (∑ i ∈ s, f i) = ∑ i ∈ s, AutomorphicRepresentationsGL.restrictRealParameterToComplex (f i) := map_sum resRCHom f s

theorem fs3 {α M : Type} [Fintype α] [AddCommMonoid M] (p : α → Prop) (f : α → M) :
    ∑ᶠ a ∈ {a | p a}, f a = ∑ a ∈ Finset.univ.filter p, f a := by
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Finset.sum_filter]
  simp [Set.indicator_apply]

section one
variable {K : Type} [Field K] [NumberField K]

theorem mk_iff (u : InfinitePlace K) (τ : K →+* ℂ) :
    mk τ = u ↔ τ = u.embedding ∨ τ = conjugate u.embedding := by
  conv_lhs => rw [← InfinitePlace.mk_embedding u]
  rw [InfinitePlace.mk_eq_iff, (ComplexEmbedding.involutive_conjugate K).eq_iff]

theorem fiber {M : Type} [AddCommMonoid M] (u : InfinitePlace K) (p : (K →+* ℂ) → Prop) (f : (K →+* ℂ) → M) :
    ∑ τ ∈ (Finset.univ.filter p).filter (fun τ => mk τ = u), f τ =
      (if p u.embedding then f u.embedding else 0) +
      (if conjugate u.embedding ≠ u.embedding ∧ p (conjugate u.embedding) then f (conjugate u.embedding) else 0) := by
  rw [Finset.filter_filter, Finset.sum_filter]
  have h1 : mk u.embedding = u := InfinitePlace.mk_embedding u
  have h2 : mk (conjugate u.embedding) = u := (InfinitePlace.mk_conjugate_eq _).trans h1
  by_cases hc : conjugate u.embedding = u.embedding
  · rw [Fintype.sum_eq_single u.embedding]
    · simp [h1, hc]
    · intro τ hτ
      rw [if_neg]
      rintro ⟨-, h⟩
      rcases (mk_iff u τ).1 h with h | h
      · exact hτ h
      · exact hτ (h.trans hc)
  · rw [Fintype.sum_eq_add u.embedding (conjugate u.embedding) (Ne.symm hc)]
    · simp [h1, h2, hc]
    · rintro τ ⟨ha, hb⟩
      rw [if_neg]
      rintro ⟨-, h⟩
      rcases (mk_iff u τ).1 h with h | h
      · exact ha h
      · exact hb h
end one

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem comp_mk (u : InfinitePlace K) : mk (u.embedding.comp (algebraMap F K)) = u.comap (algebraMap F K) := by
  rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]

theorem over_cases (σ : F →+* ℂ) (u : InfinitePlace K) (hu : u.comap (algebraMap F K) = mk σ) :
    u.embedding.comp (algebraMap F K) = σ ∨ conjugate (u.embedding.comp (algebraMap F K)) = σ := by
  rw [← InfinitePlace.mk_eq_iff, comp_mk, hu]

theorem sum_conj (φ' : Fam K) (σ : F →+* ℂ) :
    ∑ᶠ τ ∈ {τ : K →+* ℂ | τ.comp (algebraMap F K) = conjugate σ}, ComplexParameterAtEmbedding φ' τ =
      conjugateComplexParameter (∑ᶠ τ ∈ {τ : K →+* ℂ | τ.comp (algebraMap F K) = σ}, ComplexParameterAtEmbedding φ' τ) := by
  rw [fs3, fs3, conjugateComplexParameter_sum]
  have hc := ComplexEmbedding.involutive_conjugate K
  refine Finset.sum_nbij' conjugate conjugate (fun τ hτ => ?_) (fun τ hτ => ?_) (fun τ _ => hc τ)
    (fun τ _ => hc τ) (fun τ hτ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [ComplexEmbedding.conjugate_comp, hτ, ComplexEmbedding.involutive_conjugate F σ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [ComplexEmbedding.conjugate_comp, hτ]
  · rw [← Cp_conjugate_eq_flipC, hc τ]
end two
end ArtinGaloisProofs.MackeyFormulaFamilies
