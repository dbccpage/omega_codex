import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PhragmenLindelofGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem grow (C c k : ℝ) (hk : 0 < k) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t → C * Real.exp (c * t ^ 2) ≤ Real.exp (1 * Real.exp (k * t)) := by
  refine ⟨max 1 (6 * (|C| + |c|) / k ^ 3), fun t ht => ?_⟩
  have h1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
  have h2 : 6 * (|C| + |c|) / k ^ 3 ≤ t := le_trans (le_max_right _ _) ht
  have hk3 : 0 < k ^ 3 := by positivity
  have h3 : 6 * (|C| + |c|) ≤ t * k ^ 3 := by rwa [div_le_iff₀ hk3] at h2
  have hC : C ≤ Real.exp |C| := le_trans (le_abs_self C) (le_trans (by linarith) (Real.add_one_le_exp |C|))
  have e1 : C * Real.exp (c * t ^ 2) ≤ Real.exp (|C| + |c| * t ^ 2) := by
    rw [Real.exp_add]
    have : Real.exp (c * t ^ 2) ≤ Real.exp (|c| * t ^ 2) := Real.exp_le_exp.mpr (by nlinarith [le_abs_self c, sq_nonneg t])
    calc C * Real.exp (c * t ^ 2) ≤ Real.exp |C| * Real.exp (c * t ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  refine le_trans e1 (Real.exp_le_exp.mpr ?_)
  have e2 := Real.pow_div_factorial_le_exp (x := k * t) (by positivity) 3
  have e3 : |C| + |c| * t ^ 2 ≤ (k * t) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this, le_div_iff₀ (by norm_num)]
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    have a1 : |C| ≤ |C| * t ^ 2 := le_mul_of_one_le_right (abs_nonneg C) ht2
    have a2 : (6 * (|C| + |c|)) * t ^ 2 ≤ (t * k ^ 3) * t ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
    have a3 : (k * t) ^ 3 = (t * k ^ 3) * t ^ 2 := by ring
    rw [a3]; nlinarith
  linarith

theorem main : PhragmenLindelofGaussianGrowth := by
  intro E a b M C c hE hab hg hl s hsa hsb
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact hl s (Or.inl (le_antisymm hsb hsa))
  have hba : 0 < b - a := by linarith
  set k : ℝ := Real.pi / (2 * (b - a)) with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨T, hT⟩ := grow C c k hk0
  refine PhragmenLindelof.vertical_strip (f := E) (a := a) (b := b) hE.diffContOnCl ⟨k, ?_, 1, ?_⟩ (fun z hz => hl z (Or.inl hz)) (fun z hz => hl z (Or.inr hz)) hsa hsb
  · rw [hk]; exact div_lt_div_of_pos_left Real.pi_pos hba (by linarith)
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [Filter.eventually_inf_principal]
    have : ∀ᶠ z : ℂ in comap (_root_.abs ∘ im) atTop, T ≤ |z.im| := tendsto_comap.eventually (eventually_ge_atTop T)
    filter_upwards [this] with z hz hzs
    have h1 := hg z (le_of_lt hzs.1) (le_of_lt hzs.2)
    have h2 := hT |z.im| hz
    rw [sq_abs] at h2
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_trans h1 h2

end GeneralLinearForms.Proofs₂.PhragmenLindelofGrowth
