import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.ProductSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def κf (p j : ℕ) : ℝ := if j < p then (if j = 0 then 0 else (j : ℝ) + 1) else ∑ i ∈ Ico p (j + 1), (2 * (i : ℝ) + 1 - p)

theorem κf_up {p j : ℕ} (hp : 0 < p) (hj : p ≤ j) : 2 ≤ κf p j := by
  simp only [κf, if_neg (show ¬ j < p by omega)]
  have h1 : (2 * (j : ℝ) + 1 - p) ≤ ∑ i ∈ Ico p (j + 1), (2 * (i : ℝ) + 1 - p) :=
    single_le_sum (f := fun i : ℕ => 2 * (i : ℝ) + 1 - p) (fun i hi => by
      simp at hi; have : (p : ℝ) ≤ i := by exact_mod_cast hi.1
      linarith) (by simp; omega)
  have : (p : ℝ) ≤ j := by exact_mod_cast hj
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

theorem K_fin (hl : IdeleLogNormProperties k) {p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (u : Fin n → (Ad k)ˣ) :
    ∑ j : Fin n, κf p j.val * ln (u j) = Kf p n (torusLogNorm u) := by
  rw [show ∑ j : Fin n, κf p j.val * ln (u j) = ∑ j ∈ range n, κf p j * torusLogNorm u j from by
    rw [← fin_range (fun j => κf p j * torusLogNorm u j)]; exact sum_congr rfl fun j _ => by rw [torusLogNorm_fin hl]]
  rw [← sum_range_add_sum_Ico _ hpn, range_eq_Ico, sum_eq_sum_Ico_succ_bot hp, Kf]
  have h0 : κf p 0 * torusLogNorm u 0 = 0 := by simp [κf, hp]
  rw [h0, zero_add]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    simp at hj; simp [κf, show j < p by omega, show j ≠ 0 by omega]
  · refine sum_congr rfl fun j hj => ?_
    simp at hj; simp [κf, show ¬ j < p by omega]

theorem lintegral_firstCoordinate_lt_top (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) [AdeleTopologyProperties k] (C : ℝ) {p : ℕ} (hp : 0 < p) (N : ℕ)
    (hZ : ∫⁻ a : (Ad k)ˣ, ENNReal.ofReal (gz N 1 a.val * Real.exp (2 * ln a)) ∂Measure.haar < ⊤) :
    ∫⁻ a, f0 k C a * ind (p * ln a) ∂Measure.haar < ⊤ := by
  set C1 := |C| * (Real.exp 1 * ‖(1 : EE k)‖)
  have hC1 : 0 ≤ C1 := by positivity
  have hpt : ∀ a : (Ad k)ˣ, f0 k C a * ind (p * ln a) ≤
      ENNReal.ofReal ((1 + C1) ^ N) * ENNReal.ofReal (gz N 1 a.val * Real.exp (2 * ln a)) := by
    intro a
    unfold f0 ind Set.indicator
    split_ifs with h1 h2
    · simp only [Pi.one_apply, mul_one]
      have hl1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hq : 0 ≤ ln a := by
        have := h2.1; by_contra hc; push Not at hc; nlinarith
      have hq1 : ln a ≤ 1 := by have := h2.2; nlinarith
      obtain ⟨hn, hi⟩ := nrm_bd hb hl C a h1 hq hq1
      have hg := one_le_mul_decayWeight N a.val C1 hn hi
      have he : 1 ≤ Real.exp (2 * ln a) := Real.one_le_exp (by linarith)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgz : 0 ≤ gz N 1 a.val := GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.decayWeight_nonneg_adele _ _ _
      calc (1 : ℝ) ≤ (1 + C1) ^ N * gz N 1 a.val := hg
        _ ≤ (1 + C1) ^ N * gz N 1 a.val * Real.exp (2 * ln a) := le_mul_of_one_le_right (by positivity) he
        _ = _ := by ring
    all_goals simp
  calc ∫⁻ a, f0 k C a * ind (p * ln a) ∂Measure.haar ≤
      ∫⁻ a, ENNReal.ofReal ((1 + C1) ^ N) * ENNReal.ofReal (gz N 1 a.val * Real.exp (2 * ln a)) ∂Measure.haar :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((1 + C1) ^ N) * ∫⁻ a, ENNReal.ofReal (gz N 1 a.val * Real.exp (2 * ln a)) ∂Measure.haar :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ

theorem low_fin [AdeleTopologyProperties k] (C : ℝ) (N : ℕ) (σ : ℝ)
    (hZ : ∫⁻ a : (Ad k)ˣ, ENNReal.ofReal (gz N 1 a.val * Real.exp (σ * ln a)) ∂Measure.haar < ⊤) :
    ∫⁻ a : (Ad k)ˣ, ENNReal.ofReal ({a : (Ad k)ˣ | a.val ∈ box C}.indicator 1 a * Real.exp (σ * ln a)) ∂Measure.haar < ⊤ := by
  have hpt : ∀ a : (Ad k)ˣ, ENNReal.ofReal ({a : (Ad k)ˣ | a.val ∈ box C}.indicator 1 a * Real.exp (σ * ln a)) ≤
      ENNReal.ofReal ((1 + |C|) ^ N) * ENNReal.ofReal (gz N 1 a.val * Real.exp (σ * ln a)) := by
    intro a
    have hgz : 0 ≤ gz N 1 a.val := GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.decayWeight_nonneg_adele _ _ _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold Set.indicator
    split_ifs with h
    · have hg := one_le_mul_decayWeight N a.val |C| (h.1.trans (le_abs_self C)) h.2
      simp only [Pi.one_apply, one_mul]
      calc Real.exp (σ * ln a) ≤ (1 + |C|) ^ N * gz N 1 a.val * Real.exp (σ * ln a) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hg
        _ = _ := by ring
    · simp only [zero_mul]; positivity
  calc _ ≤ ∫⁻ a, ENNReal.ofReal ((1 + |C|) ^ N) * ENNReal.ofReal (gz N 1 a.val * Real.exp (σ * ln a)) ∂Measure.haar :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((1 + |C|) ^ N) * ∫⁻ a, ENNReal.ofReal (gz N 1 a.val * Real.exp (σ * ln a)) ∂Measure.haar :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ

theorem up_fin [AdeleTopologyProperties k] {N N' : ℕ} (h : N' ≤ N) (M : (Ad k)ˣ) (σ : ℝ)
    (hZ : ∫⁻ a : (Ad k)ˣ, ENNReal.ofReal (gz N' M a.val * Real.exp (σ * ln a)) ∂Measure.haar < ⊤) :
    ∫⁻ a : (Ad k)ˣ, ENNReal.ofReal (gz N M a.val * Real.exp (σ * ln a)) ∂Measure.haar < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun a => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.gz_antitone_exponent h M a.val) (Real.exp_pos _).le)) hZ

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
