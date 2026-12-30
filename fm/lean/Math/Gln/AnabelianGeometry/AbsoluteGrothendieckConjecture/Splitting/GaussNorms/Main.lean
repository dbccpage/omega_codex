import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GaussNorms.TorsionValues
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.WeightTowerSplitting.Bd
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def bd_le (r b : ℝ) (f : padicComplexPowerSeries p h) : Prop := f ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧ polyradiusGaussNorm (fun _ : Fin h => r) f ≤ b

theorem bd_le_mul {r a b : ℝ} (hr : 0 < r) {f g : padicComplexPowerSeries p h} (hf : bd_le r a f) (hg : bd_le r b g) :
    bd_le r (a * b) (f * g) :=
  ⟨mul_mem hf.1 hg.1, by
    rw [polyradiusGaussNorm_mul (fun _ => hr) hf.1 hg.1]
    exact mul_le_mul hf.2 hg.2 (polyradiusGaussNorm_nonneg _ _) ((polyradiusGaussNorm_nonneg _ _).trans hf.2)⟩

theorem bd_le_sum {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) {ι : Type*} (s : Finset ι) (f : ι → padicComplexPowerSeries p h)
    (hf : ∀ i ∈ s, bd_le r b (f i)) : bd_le r b (∑ i ∈ s, f i) :=
  ⟨sum_mem fun i hi => (hf i hi).1, polyradiusGaussNorm_const_sum_le hr s f (fun i hi => (hf i hi).1) hb fun i hi => (hf i hi).2⟩

theorem gaussNorm_zA_le_one {r : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p) (hr0 : 0 < r) (f : padicIntMvPowerSeries p h) : bd_le r 1 (zA p f) := by
  refine ⟨zA_mem_H f r hr, Real.iSup_le (fun t => ?_) zero_le_one⟩
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_le_one₀ (fun _ _ => by positivity) fun _ _ => pow_le_one₀ hr0.le hr.2.1.le)
  show ‖MvPowerSeries.coeff t (zA p f)‖ ≤ 1
  rw [MvPowerSeries.coeff_map, show GaussFieldAbelConverse.zc p (MvPowerSeries.coeff t f) =
    algebraMap ℚ_[p] ℂ_[p] (MvPowerSeries.coeff t f : ℤ_[p]) from rfl, padicComplex_norm_algebraMap,
    PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.norm_le_one _

theorem bd_le_mat {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) {l m n : ℕ} {M : Matrix (Fin l) (Fin m) (padicComplexPowerSeries p h)}
    {M' : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)} (hM : ∀ i j, bd_le r a (M i j)) (hM' : ∀ i j, bd_le r b (M' i j))
    (i : Fin l) (j : Fin n) : bd_le r (a * b) ((M * M') i j) := by
  rw [Matrix.mul_apply]
  exact bd_le_sum hr (mul_nonneg ha hb) _ _ fun k _ => bd_le_mul hr (hM i k) (hM' k j)

theorem bd_le_pow {r a : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p) (hr0 : 0 < r) (ha : 0 ≤ a) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (padicComplexPowerSeries p h)} (hM : ∀ i j, bd_le r a (M i j)) (k : ℕ) :
    ∀ i j, bd_le r (a ^ k) ((M ^ k) i j) := by
  induction k with
  | zero =>
    intro i j
    have := gaussNorm_zA_le_one hr hr0 (if i = j then (1 : padicIntMvPowerSeries p h) else 0)
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs at this ⊢
    · rwa [map_one] at this
    · rwa [map_zero] at this
  | succ k ih => rw [pow_succ, pow_succ]; exact bd_le_mat hr0 (pow_nonneg ha k) ha ih hM

theorem bd_Bd (p : ℕ) [hp : Fact p.Prime] : R.SenOperatorGaussNormBound p := by
  intro h R act N U T hS L E f
  obtain ⟨n1, c, hc⟩ := hS.2.2.2.1
  refine ⟨n1, f.natDegree * |c|, fun n hn => ?_⟩
  have hr := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) n
  have hP : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hr0 : 0 < torsionPointRadius p n := Real.rpow_pos_of_pos (by linarith) _
  have hM : (1 : ℝ) ≤ (p : ℝ) ^ ((n : ℝ) + |c|) := Real.one_le_rpow hP (by positivity)
  have hT : ∀ i j, bd_le (torsionPointRadius p n) ((p : ℝ) ^ ((n : ℝ) + |c|)) (T i j) := fun i j =>
    ⟨hS.2.2.1 _ hr i j, (hc n hn i j).trans (Real.rpow_le_rpow_of_exponent_le hP (by linarith [le_abs_self c]))⟩
  have hf : ∀ i j, bd_le (torsionPointRadius p n) (((p : ℝ) ^ ((n : ℝ) + |c|)) ^ f.natDegree) ((Polynomial.aeval T f) i j) := by
    intro i j
    rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
    refine bd_le_sum hr0 (by positivity) _ _ fun k hk => ?_
    have h1 := bd_le_mul hr0 (gaussNorm_zA_le_one hr hr0 (f.coeff k : padicIntMvPowerSeries p h)) (bd_le_pow hr hr0 (by positivity) hT k i j)
    rw [map_intCast, one_mul] at h1
    have e : (f.coeff k • T ^ k) i j = (f.coeff k : padicComplexPowerSeries p h) * (T ^ k) i j := by
      ext t
      have : (f.coeff k : padicComplexPowerSeries p h) * (T ^ k) i j = f.coeff k • (T ^ k) i j := (zsmul_eq_mul _ _).symm
      rw [this]
      rfl
    erw [e]
    exact ⟨h1.1, h1.2.trans (pow_le_pow_right₀ hM (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))⟩
  intro i j
  have h2 := bd_le_mat hr0 (by positivity) zero_le_one (M' := E.map (zA p))
    (bd_le_mat hr0 zero_le_one (by positivity) (M := L.map (zA p)) (fun i j => gaussNorm_zA_le_one hr hr0 _) hf)
    (fun i j => gaussNorm_zA_le_one hr hr0 _) i j
  rw [one_mul, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h2
  refine ⟨h2.1, h2.2.trans_eq ?_⟩
  congr 1
  ring

end
end AbsoluteGrothendieck.WeightTowerSplitting.Bd
