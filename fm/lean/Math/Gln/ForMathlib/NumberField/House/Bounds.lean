import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds

open Module Polynomial

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}

theorem house_le_iff_forall_embedding {x : K} : house x ≤ B ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B :=
  canonicalEmbedding.norm_le_iff x B

theorem house_le_iff_forall_infinitePlace {x : K} {C : ℝ} :
    house x ≤ C ↔ ∀ w : InfinitePlace K, w x ≤ C := by
  rw [house, canonicalEmbedding.norm_le_iff, InfinitePlace.le_iff_le]

theorem InfinitePlace.le_house (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  house_le_iff_forall_infinitePlace.1 le_rfl w

theorem house_map_le {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ) (x : K) :
    house (φ x) ≤ house x :=
  house_le_iff_forall_embedding.2 fun τ ↦ norm_embedding_le_house x (τ.comp φ)

theorem house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  simpa only [house, map_sub] using norm_sub_le _ _

namespace House

noncomputable scoped instance normedCommRing : NormedCommRing (𝓞 K) :=
  .induced _ _ ((canonicalEmbedding K).comp (algebraMap _ K))
    ((canonicalEmbedding_injective K).comp RingOfIntegers.coe_injective)

@[simp] theorem norm_eq_house (a : 𝓞 K) : ‖a‖ = house (a : K) := rfl

scoped instance instNormOneClassRingOfIntegers : NormOneClass (𝓞 K) := ⟨by simp [house]⟩

end House

theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm

theorem abs_trace_le_finrank_mul_house (θ : K) :
    |(Algebra.trace ℚ K θ : ℝ)| ≤ finrank ℚ K * house θ :=
  calc |(Algebra.trace ℚ K θ : ℝ)| = ‖∑ τ : K →+* ℂ, τ θ‖ := by simp [← ratCast_trace_eq_sum]
    _ ≤ ∑ _τ : K →+* ℂ, house θ := norm_sum_le_of_le _ fun τ _ ↦ norm_embedding_le_house θ τ
    _ = finrank ℚ K * house θ := by simp [Embeddings.card]

end NumberField
