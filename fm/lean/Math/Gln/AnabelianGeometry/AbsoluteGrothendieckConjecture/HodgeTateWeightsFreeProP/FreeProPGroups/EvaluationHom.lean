import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.MaximalIdealPowers
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries Filter Topology Finset.HasAntidiagonal

noncomputable section

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

theorem deg_finite (n : ℕ) : {M : Fin d →₀ ℕ | M.degree < n}.Finite := by
  refine (Set.finite_range (fun f : Fin d → Fin n =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))).subset ?_
  intro M hM
  have hM' : M.degree < n := hM
  refine ⟨fun i => ⟨M i, lt_of_le_of_lt ?_ hM'⟩, ?_⟩
  · rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (f := fun j => M j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · ext i
    simp

theorem tendsto_pow_cofinite_of_finite_sublevel {α : Type} (e : α → ℕ) (he : ∀ n, {x | e x < n}.Finite) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r < 1) : Tendsto (fun x => r ^ e x) cofinite (𝓝 0) := by
  have ht : Tendsto e cofinite atTop := by
    refine tendsto_atTop.2 fun n => Filter.eventually_cofinite.2 ?_
    simpa [not_le] using he n
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp ht

variable {p}

def maxCoordNorm (z : Fin d → ℂ_[p]) : ℝ := ((Finset.univ.sup fun k => ‖z k‖₊ : NNReal) : ℝ)

theorem maxCoordNorm_nonneg (z : Fin d → ℂ_[p]) : 0 ≤ maxCoordNorm z := NNReal.coe_nonneg _

theorem norm_le_maxCoordNorm (z : Fin d → ℂ_[p]) (k : Fin d) : ‖z k‖ ≤ maxCoordNorm z := by
  have : ‖z k‖₊ ≤ Finset.univ.sup fun k => ‖z k‖₊ := Finset.le_sup (f := fun k => ‖z k‖₊) (Finset.mem_univ k)
  exact_mod_cast this

theorem maxCoordNorm_lt (z : Fin d → ℂ_[p]) (hz : ∀ k, ‖z k‖ < 1) : maxCoordNorm z < 1 := by
  have : (Finset.univ.sup fun k => ‖z k‖₊ : NNReal) < 1 := by
    rw [Finset.sup_lt_iff (by norm_num)]
    intro k _
    have := hz k
    exact_mod_cast this
  exact_mod_cast this

theorem norm_monomial_le_maxCoordNorm_pow (z : Fin d → ℂ_[p]) (M : Fin d →₀ ℕ) :
    ‖∏ k, z k ^ M k‖ ≤ maxCoordNorm z ^ M.degree := by
  rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxCoordNorm z k) _

def seriesEvalTerm (z : Fin d → ℂ_[p]) (f : padicIntMvPowerSeries p d) (M : Fin d →₀ ℕ) : ℂ_[p] :=
  (rankOneBaseCp p).ι (coeff M f) * ∏ k, z k ^ M k

theorem seriesEvalTerm_le (z : Fin d → ℂ_[p]) (f : padicIntMvPowerSeries p d) (M : Fin d →₀ ℕ) :
    ‖seriesEvalTerm z f M‖ ≤ maxCoordNorm z ^ M.degree := by
  unfold seriesEvalTerm
  rw [norm_mul, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
  calc ‖coeff M f‖ * ‖∏ k, z k ^ M k‖ ≤ 1 * maxCoordNorm z ^ M.degree :=
        mul_le_mul (PadicInt.norm_le_one _) (norm_monomial_le_maxCoordNorm_pow z M) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem seriesEvalTerm_summable (z : Fin d → ℂ_[p]) (hz : ∀ k, ‖z k‖ < 1) (f : padicIntMvPowerSeries p d) :
    Summable (seriesEvalTerm z f) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  refine squeeze_zero_norm (seriesEvalTerm_le z f) ?_
  exact tendsto_pow_cofinite_of_finite_sublevel (fun M : Fin d →₀ ℕ => M.degree) (deg_finite (d := d))
    (maxCoordNorm_nonneg z) (maxCoordNorm_lt z hz)

theorem evalPadicIntSeries_eq_tsum (z : Fin d → ℂ_[p]) (f : padicIntMvPowerSeries p d) :
    evalPadicIntSeries p z f = ∑' M, seriesEvalTerm z f M := rfl

theorem evalPadicIntSeries_add (z : Fin d → ℂ_[p]) (hz : ∀ k, ‖z k‖ < 1) (f g : padicIntMvPowerSeries p d) :
    evalPadicIntSeries p z (f + g) = evalPadicIntSeries p z f + evalPadicIntSeries p z g := by
  rw [evalPadicIntSeries_eq_tsum, evalPadicIntSeries_eq_tsum, evalPadicIntSeries_eq_tsum,
    ← (seriesEvalTerm_summable z hz f).tsum_add (seriesEvalTerm_summable z hz g)]
  congr 1
  funext M
  simp [seriesEvalTerm, add_mul]

theorem evalPadicIntSeries_one (z : Fin d → ℂ_[p]) : evalPadicIntSeries p z 1 = 1 := by
  rw [evalPadicIntSeries_eq_tsum, tsum_eq_single 0]
  · simp [seriesEvalTerm]
  · intro M hM
    simp [seriesEvalTerm, coeff_one, hM]

theorem evalPadicIntSeries_zero (z : Fin d → ℂ_[p]) : evalPadicIntSeries p z 0 = 0 := by
  simp [evalPadicIntSeries_eq_tsum, seriesEvalTerm]

theorem seriesEvalTerm_mul (z : Fin d → ℂ_[p]) (f g : padicIntMvPowerSeries p d) (M : Fin d →₀ ℕ) :
    seriesEvalTerm z (f * g) M =
      ∑ kl ∈ antidiagonal M, seriesEvalTerm z f kl.1 * seriesEvalTerm z g kl.2 := by
  unfold seriesEvalTerm
  rw [coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [mem_antidiagonal] at hkl
  rw [map_mul, ← hkl]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem evalPadicIntSeries_mul (z : Fin d → ℂ_[p]) (hz : ∀ k, ‖z k‖ < 1) (f g : padicIntMvPowerSeries p d) :
    evalPadicIntSeries p z (f * g) = evalPadicIntSeries p z f * evalPadicIntSeries p z g := by
  have hfg : Summable fun x : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) =>
      seriesEvalTerm z f x.1 * seriesEvalTerm z g x.2 := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    refine squeeze_zero_norm (a := fun x => maxCoordNorm z ^ (x.1.degree + x.2.degree))
      (fun x => ?_) ?_
    · rw [norm_mul, pow_add]
      exact mul_le_mul (seriesEvalTerm_le z f _) (seriesEvalTerm_le z g _) (norm_nonneg _)
        (pow_nonneg (maxCoordNorm_nonneg z) _)
    · refine tendsto_pow_cofinite_of_finite_sublevel (fun x : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) => x.1.degree + x.2.degree)
        (fun n => ?_) (maxCoordNorm_nonneg z) (maxCoordNorm_lt z hz)
      refine ((deg_finite (d := d) n).prod (deg_finite (d := d) n)).subset ?_
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩
  rw [evalPadicIntSeries_eq_tsum, evalPadicIntSeries_eq_tsum, evalPadicIntSeries_eq_tsum,
    (seriesEvalTerm_summable z hz f).tsum_mul_tsum_eq_tsum_sum_antidiagonal
      (seriesEvalTerm_summable z hz g) hfg]
  congr 1
  funext M
  exact seriesEvalTerm_mul z f g M

variable (p)

def seriesEvalRingHom (z : Fin d → ℂ_[p]) (hz : ∀ k, ‖z k‖ < 1) : padicIntMvPowerSeries p d →+* ℂ_[p] where
  toFun := evalPadicIntSeries p z
  map_one' := evalPadicIntSeries_one z
  map_mul' := evalPadicIntSeries_mul z hz
  map_zero' := evalPadicIntSeries_zero z
  map_add' := evalPadicIntSeries_add z hz

theorem seriesEvalRingHom_apply (z : Fin d → ℂ_[p]) (hz : ∀ k, ‖z k‖ < 1) (f : padicIntMvPowerSeries p d) :
    seriesEvalRingHom p z hz f = evalPadicIntSeries p z f := rfl

theorem evalPadicIntSeries_X (z : Fin d → ℂ_[p]) (j : Fin d) : evalPadicIntSeries p z (X j) = z j := by
  rw [evalPadicIntSeries_eq_tsum, tsum_eq_single (Finsupp.single j 1)]
  · simp only [seriesEvalTerm, coeff_X, if_true, map_one, one_mul]
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro M hM
    simp [seriesEvalTerm, coeff_X, hM]

theorem exists_norm_evalPadicIntSeries_le_pow (z : Fin d → ℂ_[p]) (hz : ∀ k, ‖z k‖ < 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ k (f : padicIntMvPowerSeries p d), f ∈ padicSeriesMaximalIdeal p d ^ k → ‖evalPadicIntSeries p z f‖ ≤ s ^ k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have hpinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  refine ⟨max (maxCoordNorm z) (p : ℝ)⁻¹, le_max_of_le_left (maxCoordNorm_nonneg z),
    max_lt (maxCoordNorm_lt z hz) hpinv1, fun k f hf => ?_⟩
  set s := max (maxCoordNorm z) (p : ℝ)⁻¹ with hs
  have hs0 : 0 ≤ s := le_max_of_le_left (maxCoordNorm_nonneg z)
  have hs1 : s ≤ 1 := (max_lt (maxCoordNorm_lt z hz) hpinv1).le
  rw [evalPadicIntSeries_eq_tsum]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun M => ?_
  obtain ⟨c, hc⟩ := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p k f).1 hf M
  unfold seriesEvalTerm
  rw [norm_mul, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, hc, norm_mul, norm_pow, PadicInt.norm_p]
  calc (p : ℝ)⁻¹ ^ (k - M.degree) * ‖c‖ * ‖∏ i, z i ^ M i‖
      ≤ s ^ (k - M.degree) * 1 * s ^ M.degree := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hpinv0 (le_max_right _ _) _)
          (PadicInt.norm_le_one c) (norm_nonneg _) (pow_nonneg hs0 _))
          ((norm_monomial_le_maxCoordNorm_pow z M).trans (pow_le_pow_left₀ (maxCoordNorm_nonneg z) (le_max_left _ _) _))
          (norm_nonneg _) (by positivity)
    _ = s ^ (k - M.degree + M.degree) := by rw [mul_one, pow_add]
    _ ≤ s ^ k := pow_le_pow_of_le_one hs0 hs1 (by omega)

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₃ {ζ : ℂ_[p]} {n : ℕ} (h : ζ ^ (p ^ n) = 1) : ‖ζ - 1‖ < 1 :=
  AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ n ζ h

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
