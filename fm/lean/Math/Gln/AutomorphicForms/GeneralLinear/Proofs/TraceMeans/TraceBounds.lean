import Gln.AutomorphicForms.GeneralLinear.TraceMeans.Statement

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RefinedMultiplicityOne₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

variable {k : Type} [Field k] [NumberField k] (S : Finset (Pl k))

def W (σ : ℝ) (v : Pl k) : ℝ := Real.log (q v) * q v ^ (-σ)

lemma summable_trace_weighted {σ : ℝ} (hs : Summable (W (k := k) σ)) (hw : ∀ v : Pl k, 0 ≤ W σ v) (φ : Pl k → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hφ : ∀ v ∉ S, ‖φ v‖ ≤ C) : Summable fun v => if v ∈ S then (0 : ℂ) else φ v * (W σ v : ℝ) := by
  refine Summable.of_norm_bounded (hs.mul_left C) fun v => ?_
  split_ifs with h
  · simpa using mul_nonneg hC (hw v)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw v)]
    exact mul_le_mul_of_nonneg_right (hφ v h) (hw v)

lemma mean_eq (φ : Pl k → ℂ) (σ : ℝ) :
    mean S φ σ = (σ - 1 : ℝ) * ∑' v, if v ∈ S then (0 : ℂ) else φ v * (W σ v : ℝ) := rfl

lemma mean_lin {σ : ℝ} (f1 f2 f3 f4 : Pl k → ℂ)
    (h1 : Summable fun v => if v ∈ S then (0 : ℂ) else f1 v * (W σ v : ℝ))
    (h2 : Summable fun v => if v ∈ S then (0 : ℂ) else f2 v * (W σ v : ℝ))
    (h3 : Summable fun v => if v ∈ S then (0 : ℂ) else f3 v * (W σ v : ℝ))
    (h4 : Summable fun v => if v ∈ S then (0 : ℂ) else f4 v * (W σ v : ℝ)) :
    mean S (fun v => f1 v - f2 v - f3 v + f4 v) σ = mean S f1 σ - mean S f2 σ - mean S f3 σ + mean S f4 σ := by
  simp only [mean_eq]
  rw [← mul_sub, ← mul_sub, ← mul_add, ← h1.tsum_sub h2, ← (h1.sub h2).tsum_sub h3, ← ((h1.sub h2).sub h3).tsum_add h4]
  congr 2
  funext v
  split_ifs
  · simp
  · ring

lemma mean_real (r : Pl k → ℝ) (σ : ℝ) :
    (mean S (fun v => (r v : ℂ)) σ).re = (σ - 1) * ∑' v, if v ∈ S then 0 else r v * W σ v := by
  have : (fun v => if v ∈ S then (0 : ℂ) else (r v : ℂ) * (W σ v : ℝ))
      = fun v => ((if v ∈ S then 0 else r v * W σ v : ℝ) : ℂ) := by
    funext v; split_ifs <;> simp
  rw [mean_eq, this, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma tr_le (a : Multiset ℂ) (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.sum‖ ≤ a.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have h1 := h z (Multiset.mem_cons_self z s)
    push_cast
    linarith [norm_add_le z s.sum]

end GeneralLinearForms.Proofs₂.RefinedMultiplicityOne₂
