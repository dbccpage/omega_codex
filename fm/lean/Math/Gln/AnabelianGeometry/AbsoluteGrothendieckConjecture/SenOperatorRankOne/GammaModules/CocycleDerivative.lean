import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.VectorNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.CocycleCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

abbrev constSeriesBasisVector (p : ℕ) [Fact p.Prime] {R : ℕ} (j : Fin R) : cpSeriesVector p R := Pi.single j 1

theorem constSeriesBasisVector_same (j : Fin R) : constSeriesBasisVector p j j = 1 := Pi.single_eq_same _ _

theorem constSeriesBasisVector_ne {i j : Fin R} (h : i ≠ j) : constSeriesBasisVector p j i = 0 := Pi.single_eq_of_ne h _

theorem mulVec_e (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) ℂ_[p])) (j : Fin R) :
    M.mulVec (constSeriesBasisVector p j) = fun i => M i j := by
  funext i
  simp [constSeriesBasisVector, Matrix.mulVec, dotProduct, Pi.single_apply]

def cocycleDiffQuotEntry (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (b : ℤ_[p]) (i j : Fin R) :
    MvPowerSeries (Fin 1) ℂ_[p] :=
  MvPowerSeries.C ((rankOneBaseCp p).ι (b - 1))⁻¹ *
    MvPowerSeries.map (rankOneBaseCp p).ι (U b i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j)

theorem cocycleDiffQuotOperator_constSeriesBasisVector (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (b : ℤ_[p]) (j i : Fin R) :
    cocycleDiffQuotOperator p U b (constSeriesBasisVector p j) i = cocycleDiffQuotEntry U b i j := by
  have hs : (fun k => binomialSubstCp b (constSeriesBasisVector p j k)) = constSeriesBasisVector p j := by
    funext k
    by_cases hk : k = j
    · subst hk; rw [constSeriesBasisVector_same, binomialSubstCp_hom]; exact map_one _
    · rw [constSeriesBasisVector_ne hk, binomialSubstCp_hom]; exact map_zero _
  show (((rankOneBaseCp p).ι (b - 1))⁻¹ • (cocycleOperator p U b - 1)) (constSeriesBasisVector p j) i = _
  rw [LinearMap.smul_apply, LinearMap.sub_apply, cocycleOperator_apply, hs, mulVec_e,
    Module.End.one_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_C_mul, cocycleDiffQuotEntry]
  congr 1
  rw [map_sub]
  congr 1
  by_cases hij : i = j
  · subst hij; rw [constSeriesBasisVector_same, Matrix.one_apply_eq, map_one]
  · rw [constSeriesBasisVector_ne hij, Matrix.one_apply_ne hij, map_zero]

theorem constSeriesBasisVector_mem_tateAlgebra (r : ℝ) (j i : Fin R) :
    constSeriesBasisVector p j i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  by_cases h : i = j
  · subst h; rw [constSeriesBasisVector_same]; exact Subring.one_mem _
  · rw [constSeriesBasisVector_ne h]; exact Subring.zero_mem _

theorem vectorGaussNorm_constSeriesBasisVector_le_one (r : ℝ) (j : Fin R) :
    vectorGaussNorm r (constSeriesBasisVector p j) ≤ 1 := by
  refine vectorGaussNorm_le_of_forall_le r 1 zero_le_one _ fun i => ?_
  by_cases h : i = j
  · subst h; rw [constSeriesBasisVector_same, ← map_one (MvPowerSeries.C (σ := Fin 1) (R := ℂ_[p])),
      AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C, norm_one]
  · rw [constSeriesBasisVector_ne h, ← map_zero (MvPowerSeries.C (σ := Fin 1) (R := ℂ_[p])),
      AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C, norm_zero]; exact zero_le_one

theorem apply_constSeriesBasisVector_mem_and_gaussNorm_le {r ε : ℝ} (hε : 0 ≤ ε) {φ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) (j i : Fin R) :
    φ (constSeriesBasisVector p j) i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (φ (constSeriesBasisVector p j) i) ≤ ε := by
  obtain ⟨hm, hb⟩ := h (constSeriesBasisVector p j) (fun i => constSeriesBasisVector_mem_tateAlgebra r j i)
  refine ⟨hm i, (polyradiusGaussNorm_le_vectorGaussNorm r _ i).trans (hb.trans ?_)⟩
  exact (mul_le_mul_of_nonneg_left (vectorGaussNorm_constSeriesBasisVector_le_one r j) hε).trans (mul_one ε).le

theorem cocycleDiffQuotEntry_sub_coeff (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) {r ε : ℝ} (hε : 0 ≤ ε)
    (b b' : ℤ_[p]) (h : hasOperatorNormLe p r ε (cocycleDiffQuotOperator p U b - cocycleDiffQuotOperator p U b')) (i j : Fin R) (m : ℕ) :
    ‖oneVarMvSeriesCoeff (cocycleDiffQuotEntry U b i j) m - oneVarMvSeriesCoeff (cocycleDiffQuotEntry U b' i j) m‖ * r ^ m ≤ ε := by
  obtain ⟨hm, hb⟩ := apply_constSeriesBasisVector_mem_and_gaussNorm_le hε h j i
  rw [LinearMap.sub_apply, Pi.sub_apply, cocycleDiffQuotOperator_constSeriesBasisVector, cocycleDiffQuotOperator_constSeriesBasisVector] at hm hb
  have := (norm_oneVarCoeff_mul_pow_le_gaussNorm r _ hm m).trans hb
  rwa [oneVarMvSeriesCoeff, map_sub] at this

theorem cocycleDiffQuotEntry_coeff_bd (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) {r ε : ℝ} (hε : 0 ≤ ε)
    (b : ℤ_[p]) (h : hasOperatorNormLe p r ε (cocycleDiffQuotOperator p U b)) (i j : Fin R) (m : ℕ) :
    ‖oneVarMvSeriesCoeff (cocycleDiffQuotEntry U b i j) m‖ * r ^ m ≤ ε := by
  obtain ⟨hm, hb⟩ := apply_constSeriesBasisVector_mem_and_gaussNorm_le hε h j i
  rw [cocycleDiffQuotOperator_constSeriesBasisVector] at hm hb
  exact (norm_oneVarCoeff_mul_pow_le_gaussNorm r _ hm m).trans hb

theorem cocycleDiffQuotEntry_coeff (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (b : ℤ_[p]) (i j : Fin R)
    (I : Fin 1 →₀ ℕ) :
    coeff I (cocycleDiffQuotEntry U b i j) = ((rankOneBaseCp p).ι (b - 1))⁻¹ *
      (rankOneBaseCp p).ι (coeff I (U b i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j)) := by
  rw [cocycleDiffQuotEntry, coeff_C_mul, coeff_map]

theorem punctured_closedBall_mem_nhdsNE_one (δ : ℝ) (hδ : 0 < δ) :
    {b : ℤ_[p] | b ≠ 1 ∧ ‖b - 1‖ ≤ δ} ∈ 𝓝[≠] (1 : ℤ_[p]) := by
  have h1 : Metric.closedBall (1 : ℤ_[p]) δ ∈ 𝓝[≠] (1 : ℤ_[p]) :=
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 1 hδ)
  filter_upwards [self_mem_nhdsWithin, h1] with b hb hb'
  exact ⟨hb, by rwa [Metric.mem_closedBall, dist_eq_norm] at hb'⟩

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
