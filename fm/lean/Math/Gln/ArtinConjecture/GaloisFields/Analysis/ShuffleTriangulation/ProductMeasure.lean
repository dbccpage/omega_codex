import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.GenericPoints

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MeasureTheory

namespace ArtinGaloisProofs.z6tri

def ShuffleRegion (q q' : ℕ) (A : Finset ℕ) : Set ((Fin q → ℝ) × (Fin q' → ℝ)) := {p | valid q q' (ConcatenatedTailSums q q' p) A}

theorem measurableSet_HA (q q' : ℕ) (A : Finset ℕ) : MeasurableSet (ShuffleRegion q q' A) :=
  measurableSet_decreasing_region (q + q') (fun k p => ConcatenatedTailSums q q' p (shuffleIndex q A k)) fun k => measurable_Xp q q' _

theorem HA_subset_simpJ_prod {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q'))) :
    ShuffleRegion q q' A ⊆ cornerSimplex q ×ˢ cornerSimplex q' := fun p hp => (P_iff p).2 (valid_W hA hp)

theorem mem_cornerSimplex_iff_shuffleMap_mem {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
    (u : Fin (q + q') → ℝ) : u ∈ cornerSimplex (q + q') ↔ shuffleMap q q' A u ∈ ShuffleRegion q q' A := by
  rw [simp_iff]
  exact Dn_congr fun m hm => (merge hA u hm).symm

theorem measurableSet_cornerSimplex (k : ℕ) : MeasurableSet (cornerSimplex k) := by
  have : cornerSimplex k = {u | IsAntitoneInUnitInterval k fun j => ExtendByZeroNat₂ (UpperOnesLinearMap k u) j} := by ext u; exact simp_iff k u
  rw [this]
  refine measurableSet_decreasing_region k (fun j u => ExtendByZeroNat₂ (UpperOnesLinearMap k u) j) fun j => ?_
  unfold ExtendByZeroNat₂
  split_ifs
  · exact ((continuous_apply _).comp (LinearMap.continuous_of_finiteDimensional (UpperOnesLinearMap k))).measurable
  · exact measurable_const

theorem term_eq {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
    (G : (Fin q → ℝ) × (Fin q' → ℝ) → ℂ) :
    ∫ u in cornerSimplex (q + q'), G (shuffleMap q q' A u) = ∫ p in ShuffleRegion q q' A, G p := by
  rw [← integral_indicator (measurableSet_cornerSimplex _), ← integral_indicator (measurableSet_HA q q' A)]
  have : (cornerSimplex (q + q')).indicator (fun u => G (shuffleMap q q' A u)) =
      fun u => (ShuffleRegion q q' A).indicator G (SplitCoordinatesEquiv q q' (ShuffleLinearMap q q' A u)) := by
    funext u; rw [JL_Ml_eq_shuffleMap]; simp only [Set.indicator_apply, mem_cornerSimplex_iff_shuffleMap_mem hA u]
  rw [this, integral_det (ShuffleLinearMap q q' A) (by rw [det_Ml_eq_neg_one_pow hA, abs_pow, abs_neg, abs_one, one_pow])
    (fun w => (ShuffleRegion q q' A).indicator G (SplitCoordinatesEquiv q q' w)), integral_comp_splitCoordinatesEquiv]

theorem tri_measure (q q' : ℕ) (G : (Fin q → ℝ) × (Fin q' → ℝ) → ℂ)
    (hG : IntegrableOn G (cornerSimplex q ×ˢ cornerSimplex q')) :
    ∫ p in cornerSimplex q ×ˢ cornerSimplex q', G p =
      ∑ A ∈ powersetCard q (range (q + q')), ∫ u in cornerSimplex (q + q'), G (shuffleMap q q' A u) := by
  have hPm : MeasurableSet (cornerSimplex q ×ˢ cornerSimplex q') := (measurableSet_cornerSimplex q).prod (measurableSet_cornerSimplex q')
  rw [Finset.sum_congr rfl fun A hA => term_eq hA G]
  have hint : ∀ A ∈ powersetCard q (range (q + q')), Integrable ((ShuffleRegion q q' A).indicator G) := by
    intro A hA
    have : (ShuffleRegion q q' A).indicator G = (ShuffleRegion q q' A).indicator ((cornerSimplex q ×ˢ cornerSimplex q').indicator G) := by
      rw [Set.indicator_indicator, Set.inter_eq_left.2 (HA_subset_simpJ_prod hA)]
    rw [this]; exact ((integrable_indicator_iff hPm).2 hG).indicator (measurableSet_HA q q' A)
  rw [Finset.sum_congr rfl fun A _ => (integral_indicator (measurableSet_HA q q' A)).symm,
    ← integral_finset_sum _ hint, ← integral_indicator hPm]
  apply integral_congr_ae
  filter_upwards [gen_ae q q'] with p hp
  have e1 : ∀ A, (ShuffleRegion q q' A).indicator G p = if valid q q' (ConcatenatedTailSums q q' p) A then G p else 0 := fun A => by
    simp only [Set.indicator_apply, ShuffleRegion, Set.mem_ofPred_eq]
  simp only [e1]
  rw [← Finset.sum_filter, Finset.sum_const, core q q' _ hp, nsmul_eq_mul]
  by_cases hW : IsOrderedOnBothBlocks q q' (ConcatenatedTailSums q q' p)
  · rw [if_pos hW, Set.indicator_apply, if_pos ((P_iff p).2 hW)]; simp
  · rw [if_neg hW, Set.indicator_apply, if_neg (fun h => hW ((P_iff p).1 h))]; simp

end ArtinGaloisProofs.z6tri
end
