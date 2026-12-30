import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.SenStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.SeriesEvaluation

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem shiftedEval_one (ξ : Fin 2 → ℂ_[p]) : shiftedEval p ξ 1 = 1 := shiftedEval_one₂ ξ

theorem shiftedEval_X (ξ : Fin 2 → ℂ_[p]) (i : Fin 2) :
    shiftedEval p ξ (MvPowerSeries.X i) = ξ i - 1 := shiftedEval_X₂ ξ i

theorem norm_coeff_mul_sub_one_pow_le (ξ : Fin 2 → ℂ_[p]) (r : padicIntPowerSeriesTwo p) (k : Fin 2 →₀ ℕ) :
    ‖(rankOneBaseCp p).ι (MvPowerSeries.coeff k r) * (ξ 0 - 1) ^ (k 0) * (ξ 1 - 1) ^ (k 1)‖ ≤
      ‖ξ 0 - 1‖ ^ k 0 * ‖ξ 1 - 1‖ ^ k 1 := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
  calc ‖(rankOneBaseCp p).ι (MvPowerSeries.coeff k r)‖ * (‖ξ 0 - 1‖ ^ k 0 * ‖ξ 1 - 1‖ ^ k 1)
      ≤ 1 * (‖ξ 0 - 1‖ ^ k 0 * ‖ξ 1 - 1‖ ^ k 1) := by gcongr; exact norm_rankOneBaseCp_iota_le_one₂ _
    _ = _ := one_mul _

theorem e_summable {ξ : Fin 2 → ℂ_[p]} (hξ : ∀ i, ‖ξ i - 1‖ < 1) (r : padicIntPowerSeriesTwo p) :
    Summable fun k : Fin 2 →₀ ℕ =>
      (rankOneBaseCp p).ι (MvPowerSeries.coeff k r) * (ξ 0 - 1) ^ (k 0) * (ξ 1 - 1) ^ (k 1) :=
  Summable.of_norm ((bd_summable (t := fun i => ξ i - 1) hξ).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_coeff_mul_sub_one_pow_le ξ r))

theorem e_norm_le {ξ : Fin 2 → ℂ_[p]} (hξ : ∀ i, ‖ξ i - 1‖ < 1) (r : padicIntPowerSeriesTwo p) :
    ‖shiftedEval p ξ r‖ ≤ 1 := by
  unfold shiftedEval
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k => ?_
  refine (norm_coeff_mul_sub_one_pow_le ξ r k).trans ?_
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hξ 0).le) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) (hξ 1).le)

theorem e_iota_mem {K : Subfield ℂ_[p]}
    (hQ : ∀ q : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] q ∈ K) (a : ℤ_[p]) : (rankOneBaseCp p).ι a ∈ K := by
  rw [rankOneBaseCp_iota_eq_algebraMap]
  exact hQ _

theorem coeff_mul_sub_one_pow_mem {K : Subfield ℂ_[p]} (hQ : ∀ q : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] q ∈ K)
    {ξ : Fin 2 → ℂ_[p]} (hξ : ∀ i, ξ i ∈ K) (r : padicIntPowerSeriesTwo p) (k : Fin 2 →₀ ℕ) :
    (rankOneBaseCp p).ι (MvPowerSeries.coeff k r) * (ξ 0 - 1) ^ (k 0) * (ξ 1 - 1) ^ (k 1) ∈ K :=
  K.mul_mem (K.mul_mem (e_iota_mem hQ _) (K.pow_mem (K.sub_mem (hξ 0) K.one_mem) _))
    (K.pow_mem (K.sub_mem (hξ 1) K.one_mem) _)

theorem shiftedEval_mem_subfield {K : Subfield ℂ_[p]} (hK : IsClosed (K : Set ℂ_[p]))
    (hQ : ∀ q : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] q ∈ K) {ξ : Fin 2 → ℂ_[p]} (hξ : ∀ i, ξ i ∈ K)
    (r : padicIntPowerSeriesTwo p) : shiftedEval p ξ r ∈ K := by
  unfold shiftedEval
  by_cases hs : Summable fun k : Fin 2 →₀ ℕ =>
      (rankOneBaseCp p).ι (MvPowerSeries.coeff k r) * (ξ 0 - 1) ^ (k 0) * (ξ 1 - 1) ^ (k 1)
  · exact hK.mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun s => K.sum_mem fun k _ => coeff_mul_sub_one_pow_mem hQ hξ r k)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact K.zero_mem

theorem e_iota_map {K : Subfield ℂ_[p]} (hQ : ∀ q : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] q ∈ K)
    (ι : K →+* ℂ_[p])
    (hιQ : ∀ q : ℚ_[p], ι ⟨algebraMap ℚ_[p] ℂ_[p] q, hQ q⟩ = algebraMap ℚ_[p] ℂ_[p] q)
    (a : ℤ_[p]) : ι ⟨(rankOneBaseCp p).ι a, e_iota_mem hQ a⟩ = (rankOneBaseCp p).ι a := by
  have h := hιQ (algebraMap ℤ_[p] ℚ_[p] a)
  have he : (⟨(rankOneBaseCp p).ι a, e_iota_mem hQ a⟩ : K) =
      ⟨algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a), hQ _⟩ :=
    Subtype.ext (rankOneBaseCp_iota_eq_algebraMap a)
  rw [he, h, rankOneBaseCp_iota_eq_algebraMap]

theorem map_shiftedEval {K : Subfield ℂ_[p]} (hK : IsClosed (K : Set ℂ_[p]))
    (hQ : ∀ q : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] q ∈ K) (ι : K →+* ℂ_[p]) (hι : Continuous ι)
    (hιQ : ∀ q : ℚ_[p], ι ⟨algebraMap ℚ_[p] ℂ_[p] q, hQ q⟩ = algebraMap ℚ_[p] ℂ_[p] q)
    {ξ : Fin 2 → ℂ_[p]} (hξ : ∀ i, ξ i ∈ K) (hξ1 : ∀ i, ‖ξ i - 1‖ < 1) (r : padicIntPowerSeriesTwo p) :
    ι ⟨shiftedEval p ξ r, shiftedEval_mem_subfield hK hQ hξ r⟩ = shiftedEval p (fun i => ι ⟨ξ i, hξ i⟩) r := by
  let g : (Fin 2 →₀ ℕ) → K := fun k =>
    ⟨(rankOneBaseCp p).ι (MvPowerSeries.coeff k r) * (ξ 0 - 1) ^ (k 0) * (ξ 1 - 1) ^ (k 1),
      coeff_mul_sub_one_pow_mem hQ hξ r k⟩
  have hg : HasSum g ⟨shiftedEval p ξ r, shiftedEval_mem_subfield hK hQ hξ r⟩ :=
    (Topology.IsInducing.hasSum_iff (g := K.subtype) Topology.IsInducing.subtypeVal g _).mp
      (e_summable hξ1 r).hasSum
  rw [← (hg.map ι hι).tsum_eq]
  unfold shiftedEval
  refine tsum_congr fun k => ?_
  have hgk : g k = (⟨(rankOneBaseCp p).ι (MvPowerSeries.coeff k r), e_iota_mem hQ _⟩ : K) *
      (⟨ξ 0, hξ 0⟩ - 1) ^ (k 0) * (⟨ξ 1, hξ 1⟩ - 1) ^ (k 1) := Subtype.ext (by simp [g])
  simp only [Function.comp_apply, hgk, map_mul, map_pow, map_sub, map_one,
    e_iota_map hQ ι hιQ]

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
