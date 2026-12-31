import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizRule

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_monomial_le_finsupp_prod {d : ℕ} {z : Fin d → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r)
    (M : Fin d →₀ ℕ) : ‖∏ k, z k ^ M k‖ ≤ M.prod ((fun _ : Fin d => r) · ^ ·) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz k) _

theorem tendsto_coeff_mul_monomial_cofinite {d : ℕ} {z : Fin d → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r)
    {f : MvPowerSeries (Fin d) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] d r) :
    Tendsto (fun M : Fin d →₀ ℕ => coeff M f * ∏ k, z k ^ M k) cofinite (𝓝 0) := by
  have hR : IsRestricted (fun _ : Fin d => r) f := hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hR
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_monomial_le_finsupp_prod p hz M) (norm_nonneg _)

theorem summable_coeff_mul_monomial_of_mem_tateAlgebra {d : ℕ} {z : Fin d → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r)
    {f : MvPowerSeries (Fin d) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] d r) :
    Summable (fun M : Fin d →₀ ℕ => coeff M f * ∏ k, z k ^ M k) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_coeff_mul_monomial_cofinite p hz hf)

theorem evalCpPowerSeries_add {d : ℕ} {z : Fin d → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r)
    {f g : MvPowerSeries (Fin d) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] d r)
    (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] d r) :
    evalCpPowerSeries p z (f + g) = evalCpPowerSeries p z f + evalCpPowerSeries p z g := by
  unfold evalCpPowerSeries
  rw [← (summable_coeff_mul_monomial_of_mem_tateAlgebra p hz hf).tsum_add (summable_coeff_mul_monomial_of_mem_tateAlgebra p hz hg)]
  exact tsum_congr fun M => by rw [map_add, add_mul]

theorem evalCpPowerSeries_mul {d : ℕ} {z : Fin d → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r)
    {f g : MvPowerSeries (Fin d) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] d r)
    (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] d r) :
    evalCpPowerSeries p z (f * g) = evalCpPowerSeries p z f * evalCpPowerSeries p z g := by
  classical
  unfold evalCpPowerSeries
  set u := fun M : Fin d →₀ ℕ => coeff M f * ∏ k, z k ^ M k
  set v := fun M : Fin d →₀ ℕ => coeff M g * ∏ k, z k ^ M k
  have hprod : Summable fun x : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) => u x.1 * v x.2 :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_mul_cofinite_nhds_zero (tendsto_coeff_mul_monomial_cofinite p hz hf) (tendsto_coeff_mul_monomial_cofinite p hz hg))
  rw [(summable_coeff_mul_monomial_of_mem_tateAlgebra p hz hf).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (summable_coeff_mul_monomial_of_mem_tateAlgebra p hz hg) hprod]
  refine tsum_congr fun M => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun AB hAB => ?_
  have hM : AB.1 + AB.2 = M := Finset.HasAntidiagonal.mem_antidiagonal.mp hAB
  rw [← hM]
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem evalCpPowerSeries_one {d : ℕ} (z : Fin d → ℂ_[p]) : evalCpPowerSeries p z 1 = 1 := by
  classical
  unfold evalCpPowerSeries
  rw [tsum_eq_single 0 fun M hM => by rw [coeff_one, if_neg hM, zero_mul]]
  simp

theorem evalCpPowerSeries_zero {d : ℕ} (z : Fin d → ℂ_[p]) : evalCpPowerSeries p z 0 = 0 := by
  unfold evalCpPowerSeries
  simp

def tateAlgebraEvalHom {d : ℕ} {z : Fin d → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r) :
    tateAlgebraEqualRadius ℂ_[p] d r →+* ℂ_[p] where
  toFun f := evalCpPowerSeries p z f
  map_one' := evalCpPowerSeries_one p z
  map_mul' f g := evalCpPowerSeries_mul p hz f.2 g.2
  map_zero' := evalCpPowerSeries_zero p z
  map_add' f g := evalCpPowerSeries_add p hz f.2 g.2

theorem sum_mem_and_polyradiusGaussNorm_sum_le {d : ℕ} {r : ℝ} (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin d) ℂ_[p]) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, f i ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (f i) ≤ B) :
    (∑ i ∈ s, f i) ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp [(tateAlgebraEqualRadius ℂ_[p] d r).zero_mem], ?_⟩
    simpa [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero] using hB
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    exact ⟨(tateAlgebraEqualRadius ℂ_[p] d r).add_mem h1.1 h2.1,
      (gaussNorm_equalRadius_add_le_max hr h1.1 h2.1).trans (max_le h1.2 h2.2)⟩

theorem secondMoment_gauss_neg {d : ℕ} {r : ℝ} (f : MvPowerSeries (Fin d) ℂ_[p]) :
    polyradiusGaussNorm (fun _ => r) (-f) = polyradiusGaussNorm (fun _ => r) f := by
  unfold polyradiusGaussNorm
  rw [MvPowerSeries.gaussNorm_neg]
  exact fun x => norm_neg x

theorem gauss_tr {d : ℕ} {r : ℝ} (hr : 0 < r)
    (T : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) ℂ_[p])) {B : ℝ} (hB : 1 ≤ B)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (T i j) ≤ B) :
    Matrix.trace (T * T - T) ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧
      polyradiusGaussNorm (fun _ => r) (Matrix.trace (T * T - T)) ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  have hB2 : B ≤ B ^ 2 := by nlinarith
  unfold Matrix.trace
  refine sum_mem_and_polyradiusGaussNorm_sum_le p hr _ _ (by positivity) fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply]
  have hs := sum_mem_and_polyradiusGaussNorm_sum_le p hr Finset.univ (fun k => T i k * T k i) (B := B ^ 2)
    (by positivity) fun k _ => ⟨(tateAlgebraEqualRadius ℂ_[p] d r).mul_mem (hT i k).1 (hT k i).1, by
      rw [gaussNorm_equalRadius_mul hr (hT i k).1 (hT k i).1, sq]
      exact mul_le_mul (hT i k).2 (hT k i).2
        (MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _) hB0⟩
  refine ⟨(tateAlgebraEqualRadius ℂ_[p] d r).sub_mem hs.1 (hT i i).1, ?_⟩
  rw [sub_eq_add_neg]
  refine (gaussNorm_equalRadius_add_le_max hr hs.1 ((tateAlgebraEqualRadius ℂ_[p] d r).neg_mem (hT i i).1)).trans
    (max_le hs.2 ?_)
  rw [secondMoment_gauss_neg]
  exact (hT i i).2.trans hB2

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
