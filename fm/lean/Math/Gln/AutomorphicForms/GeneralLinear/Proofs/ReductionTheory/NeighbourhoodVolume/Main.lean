import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.RationalPointsNearOne
import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Matrix Module RamanujanSelberg MeasureTheory
open scoped Classical Matrix.Norms.Operator Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem logNorm_nonpos_of_isModulus_univ {k : Type} [Field k] [NumberField k] (hL : IdeleLogNormProperties k) (M : (Ad k)ˣ) (hM : IsModulus₂ Set.univ M) : ln M ≤ 0 := by
  have h1 : ‖(1 : EE k)‖ ≤ 1 := by
    rw [show (1 : EE k) = ((fun _ => (1 : ℝ)), (fun _ => (1 : ℂ))) from rfl, Prod.norm_mk]
    exact max_le ((pi_norm_const_le _).trans (by simp)) ((pi_norm_const_le _).trans (by simp))
  have := hL.le M 1 ⟨by rw [hM.1]; exact h1, hM.2.1⟩
  simpa using this

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → AdelicAnalysis.AllIdeleLogNormProperties → St_mat → ReductionTheoryDef4 → ReductionTheoryDef3 → St_vol := by
  intro hq1 hbas hbox hcmp hsa hln _ hqm _ k _ _ _ n
  have hq : ∀ v : Pl k, 1 < q v := fun v => by linarith [(hq1 k).1 v]
  have hB := hbas k
  have hC := hcmp k n
  have hL := hln k
  obtain ⟨c, hc, hvol⟩ := vol_lb n hq hB hC hL
  obtain ⟨δ, hδ, hdisc⟩ := disc hB (hbox k) (hsa k).2.2.2.2.2
  set N1 := ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖
  have hN1 : 0 ≤ N1 := norm_nonneg _
  set κ := min 1 (δ / (4 * N1 + 1))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκδ : κ * (4 * N1 + 1) ≤ δ := by
    have := min_le_right 1 (δ / (4 * N1 + 1)); rwa [le_div_iff₀ (by positivity)] at this
  set D := finrank ℝ (Matrix (Fin n) (Fin n) (EE k))
  set A := D + n * n
  refine ⟨c * κ ^ A, A, by positivity, fun ε M hε hε2 hM => ?_⟩
  have hlnM := logNorm_nonpos_of_isModulus_univ hL M hM
  have hκε : κ * ε ≤ ε := mul_le_of_le_one_left hε.le hκ1
  have hE : Real.exp (A * ln M) ≤ Real.exp ((n * n : ℕ) * ln M) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (by simp [A]) hlnM)
  have h2 : c * κ ^ A * ε ^ A * Real.exp (A * ln M) ≤ c * ((κ * ε) ^ D * Real.exp ((n * n : ℕ) * ln M)) := by
    rw [mul_assoc c, ← mul_pow, mul_assoc c]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hE (by positivity) (by positivity)) hc.le
    exact pow_le_pow_of_le_one (by positivity) (by linarith) (by simp [A])
  have h1 : c * κ ^ A * ε ^ A * Real.exp (A * ln M) ≤ c * (ε ^ D * Real.exp ((n * n : ℕ) * ln M)) :=
    h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hκε D) (by positivity)) hc.le)
  refine ⟨(near_closed n hC ε M).measurableSet, (ENNReal.ofReal_le_ofReal h1).trans (hvol ε M hε hε2 hM), ?_⟩
  intro f hf hinv hf1
  set e := κ * ε
  have he0 : 0 < e := by positivity
  have he : e ≤ 1 / 2 := hκε.trans hε2
  have heδ : 4 * N1 * e ≤ δ := by
    have : 4 * N1 * e ≤ 4 * N1 * κ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  refine (ENNReal.ofReal_le_ofReal h2).trans ((hvol e M he0 he hM).trans ?_)
  set Se := {y : G k n | Near Set.univ e M y}
  have hSm := (near_closed n hC e M).measurableSet
  obtain ⟨-, -, hunf, -⟩ := hqm k n 0
  have hu := hunf (Se.indicator 1) (measurable_one.indicator hSm)
  rw [lintegral_indicator_one hSm] at hu
  rw [hu]
  refine lintegral_mono fun g => ?_
  by_cases h : ∃ γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, rat γ.1 * g ∈ Se
  · obtain ⟨γ0, hγ0⟩ := h
    have hz : ∀ γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, γ ≠ γ0 → Se.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * g) = 0 := fun γ hne =>
      Set.indicator_of_notMem (show rat γ.1 * g ∉ Se from fun hγ => hne (Subtype.ext (mul_inv_eq_one.1
        (near_disj n hB hC hdisc e he0.le he heδ M _ _ hγ hγ0 (γ.1 * γ0.1⁻¹) (by rw [map_mul, map_inv]; group))))) _
    refine (le_of_eq (tsum_eq_single (f := fun γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ} => Se.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * g)) γ0 hz)).trans ?_
    rw [Set.indicator_of_mem hγ0, Pi.one_apply, ← hinv γ0.1 g γ0.2]
    exact hf1 _ ⟨hγ0.1.trans hκε, hγ0.2⟩
  · push Not at h
    simp [Set.indicator_of_notMem (h _)]

end GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
