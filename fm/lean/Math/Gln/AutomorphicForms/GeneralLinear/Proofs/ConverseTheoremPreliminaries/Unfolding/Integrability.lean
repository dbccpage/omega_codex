import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.TorusExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

theorem main : St_base → GaugeTorusIntegralConverges → St_L1 := by
  intro hB hJ k _ _ _ m A hA
  have hl := hB.ln k
  have hbs := hB.bas k
  have hm := hB.mat (Ad k) m
  have ho := hB.om k m
  obtain ⟨-, r, hr⟩ := hA
  refine ⟨m + |r| + 2, fun σ hσ C => ?_⟩
  have hσ0 : 0 ≤ σ := by
    have := abs_nonneg r
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  set e : Fin m → ℝ := fun i => ((i.val : ℝ) + 1) * (σ - m + 1 + i.val) - r with he
  have he1 : ∀ i, 1 < e i := by
    intro i
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hX : |r| + 3 ≤ σ - m + 1 + i.val := by linarith
    have hX0 : 0 ≤ σ - m + 1 + i.val := by have := abs_nonneg r; linarith
    have h2 : σ - m + 1 + i.val ≤ ((i.val : ℝ) + 1) * (σ - m + 1 + i.val) :=
      le_mul_of_one_le_left hX0 (by linarith)
    have := le_abs_self r
    simp only [he]
    linarith
  obtain ⟨N, hN⟩ := hJ k m e he1
  obtain ⟨C', hC'⟩ := (hB.iw k m).1
  obtain ⟨M, B, hAB⟩ := hr (m * C' * C) N
  obtain ⟨B0, hB0, hmaj⟩ := hB.maj k m 0 C'
  obtain ⟨b, -, hbd⟩ := logNormDet_bounded_on_boundedSet ho C'
  obtain ⟨b', -, hbd'⟩ := logNormDet_bounded_on_boundedSet ho 2
  set K : ℝ := 4 ^ N * Real.exp (|r| * (2 * (Module.finrank ℚ k * Real.log 2))) with hK
  have hKp : 0 ≤ K := by positivity
  set c0 : ℝ := max B 0 * K ^ m * Real.exp (σ * (b + b')) with hc0
  have hc0p : 0 ≤ c0 := mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hKp _)) (Real.exp_pos _).le
  have hIf : ∫⁻ t, ENNReal.ofReal (Y N M e t) ∂(Measure.pi fun _ => Measure.haar) < ⊤ := hN M
  refine lt_of_le_of_lt (hmaj (fun h => (⨆ o ∈ (BoundedEntriesSet₂ C : Set (G k m)), ‖A (h * o)‖ₑ) * ENNReal.ofReal (Real.exp (σ * lnd h)))
    (fun t => ENNReal.ofReal (c0 * Y N M e t * W t))
    (((measurable_const.mul (Y_meas hbs hl N M e)).mul (W_meas hl)).ennreal_ofReal) ?_) ?_
  · intro g
    obtain ⟨y, o', t, hy, hO, eg⟩ := hC' g
    refine ⟨1, y, o', t, index_condition_zero_one, hy, hO, by rw [map_one, one_mul]; exact eg, fun c hc => ?_⟩
    have hs : (⨆ o ∈ (BoundedEntriesSet₂ C : Set (G k m)), ‖A (g * o)‖ₑ) ≤ ENNReal.ofReal (max B 0 * P N M r t) := by
      refine iSup₂_le fun o hoC => ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖A (y * dg t * (o' * o))‖ ≤ B * P N M r t := hAB y t (o' * o) hy ((ho.mul C' C o' hO).2 o hoC)
      rw [eg, mul_assoc (y * dg t)]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (P_nonneg N M r t))
    have hcv := conv hl N M r σ (t * c)
    rw [← he] at hcv
    have hreal : max B 0 * P N M r t * Real.exp (σ * lnd g) ≤ c0 * Y N M e (t * c) * W (t * c) := by
      rw [mul_assoc c0, hcv]
      calc max B 0 * P N M r t * Real.exp (σ * lnd g)
          ≤ max B 0 * (K ^ m * P N M r (t * c)) * (Real.exp (σ * (b + b')) * Real.exp (σ * ∑ i, ln ((t * c) i))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (torusMajorant_le_mul_translate hl N M r t c hc) (le_max_right _ _))
              (exp_mul_lnd_le_of_decomposition hl hm ho hσ0 hbd hbd' g y o' t c hy hO eg hc) (Real.exp_pos _).le
              (mul_nonneg (le_max_right _ _) (mul_nonneg (pow_nonneg hKp _) (P_nonneg _ _ _ _)))
        _ = c0 * (P N M r (t * c) * Real.exp (σ * ∑ i, ln ((t * c) i))) := by rw [hc0]; ring
    calc (⨆ o ∈ (BoundedEntriesSet₂ C : Set (G k m)), ‖A (g * o)‖ₑ) * ENNReal.ofReal (Real.exp (σ * lnd g))
        ≤ ENNReal.ofReal (max B 0 * P N M r t) * ENNReal.ofReal (Real.exp (σ * lnd g)) := by gcongr
      _ = ENNReal.ofReal (max B 0 * P N M r t * Real.exp (σ * lnd g)) :=
          (ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) (P_nonneg _ _ _ _))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  · have e1 : ∀ t : Fin m → (Ad k)ˣ, ENNReal.ofReal (c0 * Y N M e t * W t) *
        ENNReal.ofReal (Real.exp (-∑ i, ((m : ℝ) - 1 - 2 * i.val) * ln (t i))) = ENNReal.ofReal c0 * ENNReal.ofReal (Y N M e t) := by
      intro t
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc0p (Y_nonneg _ _ _ _)) (show 0 ≤ W t from (Real.exp_pos _).le)),
        ← ENNReal.ofReal_mul hc0p, mul_assoc, W, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top hB0 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIf)

end GeneralLinearForms.Proofs₂.WhittakerIntegrability
