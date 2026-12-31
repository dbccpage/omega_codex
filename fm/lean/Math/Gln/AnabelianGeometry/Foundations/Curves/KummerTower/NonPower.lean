import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem not_pow_adjoin_root_of_not_pow {F E : Type*} [Field F] [Field E] [Algebra F E] {l : ℕ} (hl : l.Prime)
    (h2 : l = 2 → ∃ i : F, i ^ 2 = -1) {a : F} (ha : ∀ b : F, b ^ l ≠ a) {α : E}
    (hα : α ^ l = algebraMap F E a) : ¬ ∃ β : F⟮α⟯, β ^ l = AdjoinSimple.gen F α := by
  have hirr := X_pow_sub_C_irreducible_of_prime hl ha
  have hmon : (X ^ l - C a).Monic := monic_X_pow_sub_C a hl.ne_zero
  have hroot : aeval α (X ^ l - C a) = 0 := by simp [hα]
  have hint : IsIntegral F α := ⟨_, hmon, hroot⟩
  have hmin : minpoly F α = X ^ l - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  rintro ⟨β, hβ⟩
  have hN : Algebra.norm F β ^ l = (-1) ^ l * (-a) := by
    rw [← map_pow, hβ, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hint, minpoly_gen, adjoin.powerBasis_dim, hmin,
      natDegree_X_pow_sub_C]
    simp [hl.ne_zero.symm, coeff_C]
  by_cases hl2 : l = 2
  · obtain ⟨i, hi⟩ := h2 hl2
    subst hl2
    exact ha (i * Algebra.norm F β) (by rw [mul_pow, hN, hi]; ring)
  · rw [(hl.odd_of_ne_two hl2).neg_pow] at hN
    exact ha _ (by rw [hN]; ring)

end G
end PadicSections

end
