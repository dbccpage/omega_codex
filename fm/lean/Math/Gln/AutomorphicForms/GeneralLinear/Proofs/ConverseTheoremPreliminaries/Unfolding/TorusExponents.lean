import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

theorem abel (s : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (s + j) * (T j - T (j + 1)) + (n : ℝ) * (s + n - 1) * T n =
      ∑ i ∈ Finset.range n, (s + 2 * i) * T i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    push_cast; ring

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def T (t : Fin m → (Ad k)ˣ) (i : ℕ) : ℝ := if h : i < m then ln (t ⟨i, h⟩) else 0

def P (N : ℕ) (M : (Ad k)ˣ) (r : ℝ) (t : Fin m → (Ad k)ˣ) : ℝ := ∏ i, gz N M (rt t i).val * Real.exp (-r * ln (rt t i))

def Y (N : ℕ) (M : (Ad k)ˣ) (e : Fin m → ℝ) (t : Fin m → (Ad k)ˣ) : ℝ := ∏ i, gz N M (rt t i).val * Real.exp (e i * ln (rt t i))

def W (t : Fin m → (Ad k)ˣ) : ℝ := Real.exp (∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t i))

theorem ideleLogNorm_inv (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) : ln a⁻¹ = -ln a := by
  have := hl.mul a a⁻¹
  rw [mul_inv_cancel, logNorm_one₄ hl] at this
  linarith

theorem T_fin (t : Fin m → (Ad k)ˣ) (i : Fin m) : T t i.val = ln (t i) := by
  simp [T, i.2]

theorem T_top (t : Fin m → (Ad k)ˣ) : T t m = 0 := by
  simp [T]

theorem ln_rt_eq_sub (hl : IdeleLogNormProperties k) (t : Fin m → (Ad k)ˣ) (j : Fin m) : ln (rt t j) = T t j.val - T t (j.val + 1) := by
  unfold rt
  by_cases h : j.val + 1 < m
  · rw [dif_pos h, hl.mul, ideleLogNorm_inv hl, T_fin]
    simp [T, h]
    ring
  · rw [dif_neg h, inv_one, mul_one, T_fin]
    have : T t (j.val + 1) = 0 := by simp [T, h]
    rw [this, sub_zero]

theorem ident (hl : IdeleLogNormProperties k) (t : Fin m → (Ad k)ˣ) (σ : ℝ) :
    ∑ j : Fin m, ((j.val : ℝ) + 1) * (σ - m + 1 + j.val) * ln (rt t j) =
      ∑ i : Fin m, (σ - ((m : ℝ) - 1 - 2 * i.val)) * ln (t i) := by
  have h := abel (σ - m + 1) (T t) m
  rw [Finset.sum_range, Finset.sum_range, T_top, mul_zero, add_zero] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
  · rw [ln_rt_eq_sub hl]
  · rw [T_fin]; ring

theorem conv (hl : IdeleLogNormProperties k) (N : ℕ) (M : (Ad k)ˣ) (r σ : ℝ) (t : Fin m → (Ad k)ˣ) :
    Y N M (fun i => ((i.val : ℝ) + 1) * (σ - m + 1 + i.val) - r) t * W t = P N M r t * Real.exp (σ * ∑ i, ln (t i)) := by
  unfold Y W P
  simp only [Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  have I := ident hl t σ
  have h1 : ∑ i : Fin m, (((i.val : ℝ) + 1) * (σ - m + 1 + i.val) - r) * ln (rt t i) =
      ∑ i : Fin m, ((i.val : ℝ) + 1) * (σ - m + 1 + i.val) * ln (rt t i) - r * ∑ i : Fin m, ln (rt t i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin m, -r * ln (rt t i) = -(r * ∑ i : Fin m, ln (rt t i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i : Fin m, (σ - ((m : ℝ) - 1 - 2 * i.val)) * ln (t i) =
      σ * ∑ i : Fin m, ln (t i) - ∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem T_bd (hl : IdeleLogNormProperties k) {c : Fin m → (Ad k)ˣ} (hc : (dg c : G k m) ∈ BoundedEntriesSet₂ 2) (j : ℕ) :
    |T c j| ≤ Module.finrank ℚ k * Real.log 2 := by
  unfold T
  split_ifs with hj
  · have h1 := hl.le _ 2 (mem_box_of_dg_mem_Om hc ⟨j, hj⟩).1
    have h2 := hl.le _ 2 (mem_box_of_dg_mem_Om hc ⟨j, hj⟩).2
    rw [ideleLogNorm_inv hl] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  · rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

theorem torusMajorant_le_mul_translate (hl : IdeleLogNormProperties k) (N : ℕ) (M : (Ad k)ˣ) (r : ℝ) (t c : Fin m → (Ad k)ˣ) (hc : (dg c : G k m) ∈ BoundedEntriesSet₂ 2) :
    P N M r t ≤ (4 ^ N * Real.exp (|r| * (2 * (Module.finrank ℚ k * Real.log 2)))) ^ m * P N M r (t * c) := by
  set D : ℝ := Module.finrank ℚ k * Real.log 2
  unfold P
  rw [show (4 ^ N * Real.exp (|r| * (2 * D))) ^ m = ∏ _i : Fin m, (4 ^ N * Real.exp (|r| * (2 * D))) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (decayWeight_nonneg₃ _ _ _) (Real.exp_pos _).le) fun i _ => ?_
  have g1 : gz N M (rt t i).val ≤ 4 ^ N * gz N M (rt (t * c) i).val := by
    rw [rootCoordinate_mul, Units.val_mul]
    exact decayWeight_le_mul_of_integral N M _ _ (rootCoordinate_integral_and_norm_le hc i).1 (rootCoordinate_integral_and_norm_le hc i).2
  have hLc : |ln (rt c i)| ≤ 2 * D := by
    rw [ln_rt_eq_sub hl]
    have := T_bd hl hc i.val
    have := T_bd hl hc (i.val + 1)
    calc _ ≤ |T c i.val| + |T c (i.val + 1)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hL : ln (rt (t * c) i) = ln (rt t i) + ln (rt c i) := by rw [rootCoordinate_mul, hl.mul]
  have g2 : Real.exp (-r * ln (rt t i)) ≤ Real.exp (|r| * (2 * D)) * Real.exp (-r * ln (rt (t * c) i)) := by
    rw [← Real.exp_add, Real.exp_le_exp, hL]
    have : r * ln (rt c i) ≤ |r| * (2 * D) := by
      calc r * ln (rt c i) ≤ |r * ln (rt c i)| := le_abs_self _
        _ = |r| * |ln (rt c i)| := abs_mul _ _
        _ ≤ |r| * (2 * D) := mul_le_mul_of_nonneg_left hLc (abs_nonneg r)
    linarith
  calc gz N M (rt t i).val * Real.exp (-r * ln (rt t i))
      ≤ (4 ^ N * gz N M (rt (t * c) i).val) * (Real.exp (|r| * (2 * D)) * Real.exp (-r * ln (rt (t * c) i))) :=
        mul_le_mul g1 g2 (Real.exp_pos _).le (mul_nonneg (by positivity) (decayWeight_nonneg₃ _ _ _))
    _ = _ := by ring

theorem exp_mul_lnd_le_of_decomposition (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) m) (ho : OmApi k m) {σ b b' C : ℝ} (hσ : 0 ≤ σ)
    (hb : ∀ o ∈ (BoundedEntriesSet₂ C : Set (G k m)), |lnd o| ≤ b) (hb' : ∀ o ∈ (BoundedEntriesSet₂ 2 : Set (G k m)), |lnd o| ≤ b')
    (g y o : G k m) (t c : Fin m → (Ad k)ˣ) (hy : Uni y) (hO : o ∈ BoundedEntriesSet₂ C) (e : g = y * dg t * o)
    (hc : (dg c : G k m) ∈ BoundedEntriesSet₂ 2) :
    Real.exp (σ * lnd g) ≤ Real.exp (σ * (b + b')) * Real.exp (σ * ∑ i, ln ((t * c) i)) := by
  have h1 : lnd g = ∑ i, ln (t i) + lnd o := by
    rw [e, ho.lnd.2.1, ho.lnd.2.1, logNormDet_eq_zero_of_unipotent₂ hl hm y hy, logNormDet_diagonal_eq_sum hl hm]
    ring
  have h2 : ∑ i, ln ((t * c) i) = ∑ i, ln (t i) + lnd (dg c : G k m) := by
    rw [logNormDet_diagonal_eq_sum hl hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hl.mul _ _
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  have := abs_le.1 (hb o hO)
  have := abs_le.1 (hb' _ hc)
  rw [h1, h2]; linarith

theorem continuous_torusRatio [AdeleTopologyProperties k] (i : Fin m) : Continuous fun t : Fin m → (Ad k)ˣ => rt t i := by
  unfold rt
  split_ifs
  · exact (continuous_apply _).mul (continuous_apply _).inv
  · exact (continuous_apply _).mul continuous_const

theorem Y_meas [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (N : ℕ) (M : (Ad k)ˣ) (e : Fin m → ℝ) :
    Measurable (Y N M e : (Fin m → (Ad k)ˣ) → ℝ) := by
  unfold Y
  refine Finset.measurable_prod _ fun i _ => ((measurable_decayWeight hb N M).comp (measurable_rt_val i)).mul ?_
  exact Real.measurable_exp.comp (measurable_const.mul (hl.cont.comp (continuous_torusRatio i)).measurable)

theorem W_meas [AdeleTopologyProperties k] (hl : IdeleLogNormProperties k) : Measurable (W : (Fin m → (Ad k)ˣ) → ℝ) := by
  unfold W
  exact Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_ln_apply hl i))

theorem Y_nonneg (N : ℕ) (M : (Ad k)ˣ) (e : Fin m → ℝ) (t : Fin m → (Ad k)ˣ) : 0 ≤ Y N M e t :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (decayWeight_nonneg₃ _ _ _) (Real.exp_pos _).le

theorem P_nonneg (N : ℕ) (M : (Ad k)ˣ) (r : ℝ) (t : Fin m → (Ad k)ˣ) : 0 ≤ P N M r t :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (decayWeight_nonneg₃ _ _ _) (Real.exp_pos _).le

theorem index_condition_zero_one : IsUnipotentFromRow 0 (1 : GL (Fin m) k) := by
  intro a b _ _
  rw [Units.val_one, Matrix.one_apply]

end GeneralLinearForms.Proofs₂.WhittakerIntegrability
