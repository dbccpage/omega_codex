import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

variable {k : Type} [Field k] [NumberField k]

def dirichletMeanWeight (σ : ℝ) (v : Pl k) : ℝ := Real.log (q v) * q v ^ (-σ)

theorem mean_eq_tsum_dirichletMeanWeight (φ : Pl k → ℂ) (σ : ℝ) : mean ∅ φ σ = (σ - 1 : ℝ) * ∑' v, φ v * (dirichletMeanWeight σ v : ℝ) := by
  simp only [mean, dirichletMeanWeight, Finset.notMem_empty, if_false]

theorem dirichletMeanWeight_nonneg (σ : ℝ) (v : Pl k) : 0 ≤ dirichletMeanWeight σ v :=
  have := (numberFieldPlaces_residueCard_holds k).1 v
  mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)

theorem dirichletMeanWeight_le_at_one {σ : ℝ} (h : 1 < σ) (v : Pl k) : dirichletMeanWeight σ v ≤ dirichletMeanWeight 1 v :=
  have := (numberFieldPlaces_residueCard_holds k).1 v
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (Real.log_nonneg (by linarith))

theorem norm_mul_dirichletMeanWeight (φ : Pl k → ℂ) (σ : ℝ) (v : Pl k) : ‖φ v * (dirichletMeanWeight σ v : ℝ)‖ = ‖φ v‖ * dirichletMeanWeight σ v := by
  rw [norm_mul, Complex.norm_of_nonneg (dirichletMeanWeight_nonneg σ v)]

theorem summable_norm_mul_dirichletMeanWeight {φ : Pl k → ℂ} (h : Bd φ) {σ : ℝ} (hσ : 1 < σ) : Summable fun v => ‖φ v * (dirichletMeanWeight σ v : ℝ)‖ := by
  obtain ⟨C, hC⟩ := h
  have hs : Summable (dirichletMeanWeight (k := k) σ) := (s_TraceMeans_St_mean k ∅).1 σ hσ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) (hs.mul_left C)
  rw [norm_mul_dirichletMeanWeight]
  exact mul_le_mul_of_nonneg_right (hC v) (dirichletMeanWeight_nonneg σ v)

theorem summable_mul_dirichletMeanWeight {φ : Pl k → ℂ} (h : Bd φ) {σ : ℝ} (hσ : 1 < σ) : Summable fun v => φ v * (dirichletMeanWeight σ v : ℝ) :=
  (summable_norm_mul_dirichletMeanWeight h hσ).of_norm

theorem hasDirichletMean_zero_of_summable {φ : Pl k → ℂ} (h : Summable fun v => ‖φ v‖ * dirichletMeanWeight 1 v) : HasDirichletMean₂ φ 0 := by
  have t : Tendsto (fun σ : ℝ => (σ - 1) * ∑' v, ‖φ v‖ * dirichletMeanWeight 1 v) (𝓝[>] 1) (𝓝 0) := by
    have : Continuous fun σ : ℝ => (σ - 1) * ∑' v, ‖φ v‖ * dirichletMeanWeight 1 v := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ t
  filter_upwards [self_mem_nhdsWithin] with σ h1
  have hσ : (1 : ℝ) < σ := h1
  rw [mean_eq_tsum_dirichletMeanWeight, norm_mul, Complex.norm_of_nonneg (by linarith)]
  refine mul_le_mul_of_nonneg_left (tsum_of_norm_bounded h.hasSum fun v => ?_) (by linarith)
  rw [norm_mul_dirichletMeanWeight]
  exact mul_le_mul_of_nonneg_left (dirichletMeanWeight_le_at_one hσ v) (norm_nonneg _)

theorem bounded_of_eventually_norm_le (φ : Pl k → ℂ) (C : ℝ) (h : ∀ᶠ v in cofinite, ‖φ v‖ ≤ C) : Bd φ := by
  obtain ⟨D, hD⟩ := ((eventually_cofinite.1 h).image fun v => ‖φ v‖).bddAbove
  refine ⟨max C D, fun v => ?_⟩
  by_cases hv : ‖φ v‖ ≤ C
  · exact hv.trans (le_max_left _ _)
  · exact (hD ⟨v, hv, rfl⟩).trans (le_max_right _ _)

theorem bounded_congr_cofinite {φ ψ : Pl k → ℂ} (h : Bd φ) (e : φ =ᶠ[cofinite] ψ) : Bd ψ := by
  obtain ⟨C, hC⟩ := h
  exact bounded_of_eventually_norm_le ψ C (e.mono fun v hv => hv ▸ hC v)

theorem bounded_add_of_bounded {φ ψ : Pl k → ℂ} (h : Bd φ) (h' : Bd ψ) : Bd (φ + ψ) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  exact ⟨C + D, fun v => (norm_add_le _ _).trans (add_le_add (hC v) (hD v))⟩

theorem hasDirichletMean_add {φ ψ : Pl k → ℂ} {c d : ℂ} (h : Bd φ) (h' : Bd ψ) (m : HasDirichletMean₂ φ c) (m' : HasDirichletMean₂ ψ d) : HasDirichletMean₂ (φ + ψ) (c + d) := by
  refine (Tendsto.add m m').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ h1
  rw [mean_eq_tsum_dirichletMeanWeight, mean_eq_tsum_dirichletMeanWeight, mean_eq_tsum_dirichletMeanWeight, ← mul_add, ← (summable_mul_dirichletMeanWeight h h1).tsum_add (summable_mul_dirichletMeanWeight h' h1)]
  simp only [Pi.add_apply, add_mul]

theorem hasDirichletMean_zero_of_eventually_zero {φ : Pl k → ℂ} (h : ∀ᶠ v in cofinite, φ v = 0) : HasDirichletMean₂ φ 0 := by
  refine hasDirichletMean_zero_of_summable (summable_of_hasFiniteSupport ((eventually_cofinite.1 h).subset fun v hv e => hv ?_))
  simp [e]

theorem hasDirichletMean_congr_cofinite {φ ψ : Pl k → ℂ} {c : ℂ} (h : Bd φ) (e : φ =ᶠ[cofinite] ψ) (m : HasDirichletMean₂ φ c) : HasDirichletMean₂ ψ c := by
  have z : ∀ᶠ v in cofinite, (ψ - φ) v = 0 := e.mono fun v hv => by simp [hv]
  simpa using hasDirichletMean_add h (bounded_of_eventually_norm_le _ 0 (z.mono fun v hv => by simp [hv])) m (hasDirichletMean_zero_of_eventually_zero z)

theorem re_mean_eq_tsum {φ : Pl k → ℂ} (h : Bd φ) {σ : ℝ} (hσ : 1 < σ) :
    (Summable fun v => (φ v).re * dirichletMeanWeight σ v) ∧ (mean ∅ φ σ).re = (σ - 1) * ∑' v, (φ v).re * dirichletMeanWeight σ v := by
  have s := Complex.hasSum_re (summable_mul_dirichletMeanWeight h hσ).hasSum
  simp only [Complex.re_mul_ofReal] at s
  exact ⟨s.summable, by rw [mean_eq_tsum_dirichletMeanWeight, Complex.re_ofReal_mul, s.tsum_eq]⟩

end GeneralLinearForms.LanglandsGroupStatements
