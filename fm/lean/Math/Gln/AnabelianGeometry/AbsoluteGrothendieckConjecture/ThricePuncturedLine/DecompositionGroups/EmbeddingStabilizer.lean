import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.CyclotomicCharacterLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (chi EmbeddingDecompositionGroup IsEmbeddingOverBase)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def padicEmbeddingValuationSubring (ι : Kb ℚ →+* Qb l) : ValuationSubring (Kb ℚ) :=
  ((PadicAlgCl.valued l).v.valuationSubring).comap ι

theorem mem_O_iff_norm_embedding_le_one (ι : Kb ℚ →+* Qb l) (z : Kb ℚ) : z ∈ padicEmbeddingValuationSubring l ι ↔ ‖ι z‖ ≤ 1 := by
  rw [padicEmbeddingValuationSubring, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]
  norm_cast

theorem norm_prime_Qb_pos_and_lt_one : 0 < ‖(l : Qb l)‖ ∧ ‖(l : Qb l)‖ < 1 := by
  refine ⟨norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero), ?_⟩
  rw [← map_natCast (algebraMap ℚ_[l] (Qb l)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem prime_mem_O_nonunits (ι : Kb ℚ →+* Qb l) : (l : Kb ℚ) ∈ (padicEmbeddingValuationSubring l ι).nonunits := by
  have h0 : (l : Kb ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rw [ValuationSubring.mem_nonunits_iff, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ _ h0, mem_O_iff_norm_embedding_le_one, map_inv₀, map_natCast, norm_inv, not_le]
  exact (one_lt_inv₀ (norm_prime_Qb_pos_and_lt_one l).1).2 (norm_prime_Qb_pos_and_lt_one l).2

theorem mem_Dcp_of_mem_Dec (ι : Kb ℚ →+* Qb l) {σ : AbsGaloisGroup₂ ℚ} (hσ : σ ∈ Dec (padicEmbeddingValuationSubring l ι)) : σ ∈ EmbeddingDecompositionGroup ℚ_[l] ι := by
  intro z c hz
  by_contra hne
  have h1 : 0 < ‖ι (σ z) - ι z‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (ι.injective h))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h1 (norm_prime_Qb_pos_and_lt_one l).2
  have ha : 0 < ‖(l : Qb l)‖ ^ n := pow_pos (norm_prime_Qb_pos_and_lt_one l).1 n
  obtain ⟨q, hq⟩ := Padic.rat_dense l c ha
  have hk : ∀ w : Kb ℚ, (w - q) / (l : Kb ℚ) ^ n ∈ padicEmbeddingValuationSubring l ι ↔ ‖ι w - q‖ ≤ ‖(l : Qb l)‖ ^ n := fun w => by
    rw [mem_O_iff_norm_embedding_le_one, map_div₀, map_sub, map_pow, map_natCast, map_ratCast, norm_div, norm_pow, div_le_one ha]
  have h2 : ‖ι z - q‖ ≤ ‖(l : Qb l)‖ ^ n := by
    rw [hz, ← map_ratCast (algebraMap ℚ_[l] (Qb l)), ← map_sub, norm_algebraMap']
    exact hq.le
  have h3 := (hσ _).1 ((hk z).2 h2)
  rw [map_div₀, map_sub, map_pow, map_natCast, map_ratCast, hk] at h3
  have h4 : ι (σ z) - ι z = (ι (σ z) - q) + -(ι z - q) := by ring
  have h5 := IsUltrametricDist.norm_add_le_max (ι (σ z) - q) (-(ι z - q))
  rw [← h4, norm_neg] at h5
  exact absurd (h5.trans (max_le h3 h2)) (not_le.2 hn)

theorem embeddingStabilizer_holds : Stab_Cut l := by
  intro ι
  refine ⟨padicEmbeddingValuationSubring l ι, prime_mem_O_nonunits l ι, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_padic_lift_of_mem_Dcp l ι (mem_Dcp_of_mem_Dec l ι hσ)
  exact ⟨τ, hτ, padicCyclotomicChar_eq_chi l hτ⟩

end
end AbsoluteGrothendieck.ThricePuncturedLine
