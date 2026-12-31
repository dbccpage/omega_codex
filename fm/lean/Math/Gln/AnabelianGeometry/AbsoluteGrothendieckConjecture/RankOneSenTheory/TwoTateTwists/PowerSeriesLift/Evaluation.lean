import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.PowerSeriesEvaluation

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

def evalOneVarUltrametric (y : K) (f : MvPowerSeries (Fin 1) K) : K :=
  ∑' k : ℕ, coeff (Finsupp.single 0 k) f * y ^ k

variable {r : ℝ} {y : K}

theorem tendsto_norm_coeff_single_mul_pow_cofinite {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r) :
    Tendsto (fun k : ℕ => ‖coeff (Finsupp.single (0 : Fin 1) k) f‖ * r ^ k) cofinite (𝓝 0) := by
  have h : Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t f‖ * t.prod (fun _ e => r ^ e)) cofinite (𝓝 0) :=
    hf
  have h2 := h.comp (Finsupp.single_injective (0 : Fin 1)).tendsto_cofinite
  refine h2.congr fun k => ?_
  simp [Finsupp.prod_single_index]

theorem norm_coeff_single_mul_pow_le₂ (hy : ‖y‖ ≤ r) (f : MvPowerSeries (Fin 1) K) (k : ℕ) :
    ‖coeff (Finsupp.single (0 : Fin 1) k) f * y ^ k‖ ≤ ‖coeff (Finsupp.single (0 : Fin 1) k) f‖ * r ^ k := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy k) (norm_nonneg _)

theorem summable_coeff_single_mul_pow (hy : ‖y‖ ≤ r) {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r) :
    Summable (fun k : ℕ => coeff (Finsupp.single (0 : Fin 1) k) f * y ^ k) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_coeff_single_mul_pow_le₂ hy f) (tendsto_norm_coeff_single_mul_pow_cofinite hf)

theorem evalOneVarUltrametric_le (hy : ‖y‖ ≤ r) {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r) :
    ‖evalOneVarUltrametric y f‖ ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  have hs := (summable_coeff_single_mul_pow hy hf).hasSum.tendsto_sum_nat
  have hg0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a
  refine le_of_tendsto hs.norm (Eventually.of_forall fun N => ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hg0 fun k _ => ?_
  refine (norm_coeff_single_mul_pow_le₂ hy f k).trans ?_
  have := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf (Finsupp.single 0 k)
  simpa [Finsupp.prod_single_index] using this

theorem evalOneVarUltrametric_add (hy : ‖y‖ ≤ r) {f h : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r)
    (hh : h ∈ tateAlgebraEqualRadius K 1 r) : evalOneVarUltrametric y (f + h) = evalOneVarUltrametric y f + evalOneVarUltrametric y h := by
  unfold evalOneVarUltrametric
  rw [← (summable_coeff_single_mul_pow hy hf).tsum_add (summable_coeff_single_mul_pow hy hh)]
  congr 1; funext k; rw [map_add, add_mul]

theorem evalOneVarUltrametric_sub (hy : ‖y‖ ≤ r) {f h : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r)
    (hh : h ∈ tateAlgebraEqualRadius K 1 r) : evalOneVarUltrametric y (f - h) = evalOneVarUltrametric y f - evalOneVarUltrametric y h := by
  unfold evalOneVarUltrametric
  rw [← (summable_coeff_single_mul_pow hy hf).tsum_sub (summable_coeff_single_mul_pow hy hh)]
  congr 1; funext k; rw [map_sub, sub_mul]

theorem evalOneVarUltrametric_C_mul (y c : K) (f : MvPowerSeries (Fin 1) K) :
    evalOneVarUltrametric y (C c * f) = c * evalOneVarUltrametric y f := by
  unfold evalOneVarUltrametric
  rw [← tsum_mul_left]
  congr 1; funext k; rw [coeff_C_mul, mul_assoc]

theorem evalOneVarUltrametric_one (y : K) : evalOneVarUltrametric y (1 : MvPowerSeries (Fin 1) K) = 1 := by
  unfold evalOneVarUltrametric
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    rw [coeff_one, if_neg, zero_mul]
    intro h
    exact hk (by simpa using congrArg (fun I => I 0) h)

theorem evalOneVarUltrametric_C (y c : K) : evalOneVarUltrametric y (C c : MvPowerSeries (Fin 1) K) = c := by
  have := evalOneVarUltrametric_C_mul y c 1
  rwa [mul_one, evalOneVarUltrametric_one, mul_one] at this

theorem evalOneVarUltrametric_X (y : K) : evalOneVarUltrametric y (X 0 : MvPowerSeries (Fin 1) K) = y := by
  unfold evalOneVarUltrametric
  rw [tsum_eq_single 1]
  · rw [coeff_X, if_pos rfl, one_mul, pow_one]
  · intro k hk
    rw [coeff_X, if_neg, zero_mul]
    intro h
    exact hk (by simpa using congrArg (fun I => I 0) h)

theorem evalOneVarUltrametric_mul (hy : ‖y‖ ≤ r) {f h : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r)
    (hh : h ∈ tateAlgebraEqualRadius K 1 r) : evalOneVarUltrametric y (f * h) = evalOneVarUltrametric y f * evalOneVarUltrametric y h := by
  have sf := summable_coeff_single_mul_pow hy hf
  have sh := summable_coeff_single_mul_pow hy hh
  set F : ℕ → K := fun k => coeff (Finsupp.single 0 k) f * y ^ k with hF
  set G : ℕ → K := fun k => coeff (Finsupp.single 0 k) h * y ^ k with hG
  have t1 : Tendsto F cofinite (𝓝 0) := sf.tendsto_cofinite_zero
  have t2 : Tendsto G cofinite (𝓝 0) := sh.tendsto_cofinite_zero
  have t3 : Tendsto (fun ij : ℕ × ℕ => F ij.1 * G ij.2) cofinite (𝓝 0) :=
    tendsto_mul_cofinite_nhds_zero t1 t2
  have hfg : Summable fun ij : ℕ × ℕ => F ij.1 * G ij.2 :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero t3
  show ∑' k : ℕ, coeff (Finsupp.single 0 k) (f * h) * y ^ k = (∑' k, F k) * ∑' k, G k
  rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal sf sh hfg]
  congr 1
  funext n
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.coeff_single_mul_eq_sum_antidiagonal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [← hij, pow_add, hF, hG]
  ring

theorem evalOneVarUltrametric_pow (hy : ‖y‖ ≤ r) {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r)
    (k : ℕ) : evalOneVarUltrametric y (f ^ k) = evalOneVarUltrametric y f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalOneVarUltrametric_one]
  | succ k ih => rw [pow_succ, evalOneVarUltrametric_mul hy (Subring.pow_mem _ hf k) hf, ih, pow_succ]

theorem evalOneVarUltrametric_sum (hy : ‖y‖ ≤ r) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries (Fin 1) K)
    (hF : ∀ j ∈ s, F j ∈ tateAlgebraEqualRadius K 1 r) :
    evalOneVarUltrametric y (∑ j ∈ s, F j) = ∑ j ∈ s, evalOneVarUltrametric y (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalOneVarUltrametric]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalOneVarUltrametric_add hy (hF a (Finset.mem_insert_self a s))
        (Subring.sum_mem _ fun j hj => hF j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]

theorem evalOneVarUltrametric_map {K' : Type} [NontriviallyNormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    (φ : K →+* K') (hφ : ∀ a, ‖φ a‖ = ‖a‖) (hy : ‖y‖ ≤ r) {f : MvPowerSeries (Fin 1) K}
    (hf : f ∈ tateAlgebraEqualRadius K 1 r) : evalOneVarUltrametric (φ y) (map φ f) = φ (evalOneVarUltrametric y f) := by
  have hc : Continuous φ := by
    refine AddMonoidHomClass.continuous_of_bound φ 1 fun a => ?_
    rw [one_mul, hφ]
  have key := (summable_coeff_single_mul_pow hy hf).map_tsum φ hc
  unfold evalOneVarUltrametric
  rw [key]
  congr 1; funext k
  rw [coeff_map, map_mul, map_pow]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
