import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.AbelianVarieties.UniformBounds.Markings.BlockSum
set_option autoImplicit false

namespace AbelianUniformBounds.P
open Matrix SiegelZilberPink MarkedBlockSum
theorem markingSum_holds₂ : MarkingSum := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, zc R (bl (.refl _) (ee finSumFinEquiv) (φ i) (φ' i)) = bl _ _ (zc R (φ i)) (zc R (φ' i)) :=
    fun R _ i => blockSum_map _ _ _ _ Int.cast_zero
  refine ⟨g + g', bl finSumFinEquiv finSumFinEquiv τ τ', bl (.refl _) (.refl _) E E', fun i => bl (.refl _) (ee finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], sg _ s s', by rw [blockSum_transpose, a, a', neg_blockSum], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [J_eq_blockSum (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, blockSum_transpose, blockSum_mul, Fin.sum_univ_eight, blockSum_add]
  · rw [z, cxb _ s s', neg_blockSum, blockSum_mul, c, c', ← blockSum_mul _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨bl (ee finSumFinEquiv) (ee finSumFinEquiv) u u', ⟨_, mark _ p p', fun N => (blockSum_map _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (blockSum_map _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, blockSum_mul, r, r', ← blockSum_mul _ (.refl _)]; rfl⟩
end AbelianUniformBounds.P
