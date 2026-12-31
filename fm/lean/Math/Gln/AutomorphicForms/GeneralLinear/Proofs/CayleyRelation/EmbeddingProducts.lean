import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyCharacterShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k]

theorem conjugate_conjugate_embedding₂ (σ : k →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ := star_star σ

theorem norm_one_add_placeInclusion (σ : k →+* ℂ) (c : ℂ) : mixedEmbedding.norm (1 + uS σ c) =
    if (InfinitePlace.mk σ).IsReal then |1 + c.re| else ‖1 + c‖ ^ 2 := by
  rw [mixedEmbedding.norm_apply, Finset.prod_eq_single (InfinitePlace.mk σ)]
  · by_cases h : (InfinitePlace.mk σ).IsReal
    · rw [if_pos h, mixedEmbedding.normAtPlace_apply_of_isReal h, InfinitePlace.mult, if_pos h, pow_one]
      simp [uS, h]
    · have hc := InfinitePlace.not_isReal_iff_isComplex.1 h
      rw [if_neg h, mixedEmbedding.normAtPlace_apply_of_isComplex hc, InfinitePlace.mult, if_neg h]
      congr 1
      unfold uS
      rw [dif_neg h]
      by_cases h2 : (InfinitePlace.mk σ).embedding = σ
      · simp [h2]
      · simp only [h2, if_false, Prod.snd_add, Prod.snd_one, Pi.add_apply, Pi.one_apply, Pi.single_eq_same]
        rw [← Complex.norm_conj]
        simp
  · intro w' _ hw'
    have : mixedEmbedding.normAtPlace w' (1 + uS σ c) = 1 := by
      by_cases h' : w'.IsReal
      · rw [mixedEmbedding.normAtPlace_apply_of_isReal h']
        unfold uS
        by_cases h : (InfinitePlace.mk σ).IsReal
        · rw [dif_pos h]
          have : (⟨w', h'⟩ : {w : InfinitePlace k // w.IsReal}) ≠ ⟨_, h⟩ := fun e => hw' (congrArg Subtype.val e)
          simp [Pi.single_eq_of_ne this]
        · rw [dif_neg h]; simp
      · have hc' := InfinitePlace.not_isReal_iff_isComplex.1 h'
        rw [mixedEmbedding.normAtPlace_apply_of_isComplex hc']
        unfold uS
        by_cases h : (InfinitePlace.mk σ).IsReal
        · rw [dif_pos h]; simp
        · rw [dif_neg h]
          have : (⟨w', hc'⟩ : {w : InfinitePlace k // w.IsComplex}) ≠ ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ :=
            fun e => hw' (congrArg Subtype.val e)
          simp [Pi.single_eq_of_ne this]
    rw [this, one_pow]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem embeddingProduct_mul (hS : DeterminantOperators.EmbeddingRingMapSection) (t : (k →+* ℂ) → ℕ) (x y : EE k) : sP t (x * y) = sP t x * sP t y := by
  unfold sP
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => by rw [(hS k σ).2.1, mul_pow]

theorem sS_one_add_uS (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (c : ℂ) :
    sS σ (1 + uS σ c) = if (InfinitePlace.mk σ).IsReal then ((1 + c.re : ℝ) : ℂ) else 1 + c := by
  obtain ⟨h1, -, h3, -, -, h6, -⟩ := hS k σ
  rw [h3, h1, h6]
  split_ifs <;> simp

theorem sS_one_add_uS_of_place_ne (hS : DeterminantOperators.EmbeddingRingMapSection) (σ σ' : k →+* ℂ) (c : ℂ) (h : InfinitePlace.mk σ' ≠ InfinitePlace.mk σ) :
    sS σ' (1 + uS σ c) = 1 := by
  obtain ⟨h1, -, h3, -⟩ := hS k σ'
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hS k σ
  rw [h3, h1, h9 σ' c h, add_zero]

theorem sP_one_add_uS_of_isReal (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (hr : (InfinitePlace.mk σ).IsReal) (t : (k →+* ℂ) → ℕ) (c : ℂ) :
    sP t (1 + uS σ c) = ((1 + c.re : ℝ) : ℂ) ^ t σ := by
  unfold sP
  rw [Finset.prod_eq_single σ, sS_one_add_uS hS, if_pos hr]
  · intro σ' _ hne
    rw [sS_one_add_uS_of_place_ne hS, one_pow]
    intro e
    rcases InfinitePlace.mk_eq_iff.1 e with e | e
    · exact hne e
    · have h2 : ComplexEmbedding.conjugate σ = σ := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 hr)
      apply hne
      rw [← conjugate_conjugate_embedding₂ σ', e, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sP_one_add_uS_of_not_isReal (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (hr : ¬ (InfinitePlace.mk σ).IsReal) (t : (k →+* ℂ) → ℕ) (c : ℂ) :
    sP t (1 + uS σ c) = (1 + c) ^ t σ * conj (1 + c) ^ t (ComplexEmbedding.conjugate σ) := by
  unfold sP
  have hne : σ ≠ ComplexEmbedding.conjugate σ := fun e =>
    hr (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e.symm))
  rw [Finset.prod_eq_mul σ (ComplexEmbedding.conjugate σ) hne, (hS k σ).2.2.2.2.2.2.2.2.2.1, sS_one_add_uS hS, if_neg hr]
  · intro σ' _ ⟨h1, h2⟩
    rw [sS_one_add_uS_of_place_ne hS, one_pow]
    intro e
    rcases InfinitePlace.mk_eq_iff.1 e with e | e
    · exact h1 e
    · apply h2
      rw [← e, conjugate_conjugate_embedding₂]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

end GeneralLinearForms.Proofs₂.CayleyCharacterShift
