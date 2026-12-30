import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.UnitEmbeddingProducts.EmbeddingFibres

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField ComplexEmbedding
open scoped ComplexConjugate

variable {k : Type} [Field k] [NumberField k] (F : IntermediateField ℚ k)

theorem conjugate_conjugate_embedding (ψ : F →+* ℂ) : conjugate (conjugate ψ) = ψ :=
  RingHom.ext fun x => by simp

theorem conjugate_ne_self_of_isCMField [IsCMField F] (ψ : F →+* ℂ) : conjugate ψ ≠ ψ := fun h =>
  IsTotallyComplex.complexEmbedding_not_isReal ψ (isReal_iff.mpr h)

noncomputable abbrev conjugatePairReps : Finset (F →+* ℂ) := involutionPairReps (fun ψ : F →+* ℂ => conjugate ψ)

abbrev embeddingsOverCMType : Type := Σ ψ : conjugatePairReps F, embeddingsOver F ψ.1

theorem card_embeddingsOverCMType [IsCMField F] (e : ℕ) (he : 2 * e = Module.finrank ℚ k) :
    Fintype.card (embeddingsOverCMType F) = e := by
  have h1 := two_mul_card_involutionPairReps (fun ψ : F →+* ℂ => conjugate ψ) (conjugate_conjugate_embedding F) (conjugate_ne_self_of_isCMField F)
  rw [NumberField.Embeddings.card F ℂ] at h1
  have h2 := Module.finrank_mul_finrank ℚ F k
  have h3 : Fintype.card (embeddingsOverCMType F) = (conjugatePairReps F).card * Module.finrank F k := by
    rw [Fintype.card_sigma]
    simp only [card_embeddingsOver, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  rw [h3]
  have h4 : 2 * ((conjugatePairReps F).card * Module.finrank F k) = 2 * e := by
    rw [he, ← h2, ← h1, mul_assoc]
  omega

theorem prod_embeddingsOverCMType_eq_prod_norm (x : k) :
    ∏ p : embeddingsOverCMType F, embeddingsOverToRingHom F p.1.1 p.2 x = ∏ ψ ∈ conjugatePairReps F, ψ (Algebra.norm F x) := by
  rw [Fintype.prod_sigma]
  simp only [prod_embeddingsOver_eq_norm]
  exact Finset.prod_coe_sort (conjugatePairReps F) (fun ψ => ψ (Algebra.norm F x))

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
