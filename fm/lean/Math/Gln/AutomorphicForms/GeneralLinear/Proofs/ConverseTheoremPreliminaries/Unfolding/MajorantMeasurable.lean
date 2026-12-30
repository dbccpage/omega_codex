import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Convergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Counting.CardinalityBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldedMajorantBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant GeneralLinearForms.Proofs₂.WhittakerIntegrability

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def TranslateSupMajorant (A : G k (m + 1) → G k m → ℂ) (C' : ℝ) (g : G k m) : ℝ≥0∞ :=
  ⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))), ⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k m)), ‖A o' (g * o)‖ₑ

theorem measurable_translateSupMajorant (A : G k (m + 1) → G k m → ℂ) (C' : ℝ) (hc : ∀ o', Continuous (A o')) : Measurable (TranslateSupMajorant A C') := by
  have h1 : LowerSemicontinuous (TranslateSupMajorant A C') :=
    lowerSemicontinuous_biSup fun o' _ => lowerSemicontinuous_biSup fun o _ =>
      (((hc o').comp (continuous_mul_const o)).enorm).lowerSemicontinuous
  exact h1.measurable

theorem translateSupMajorant_rat_unipotent_mul (hb : St_base) (A : G k (m + 1) → G k m → ℂ) (C' : ℝ) (hA : ∀ o', IsUnipotentEquivariant₃ 1 (A o'))
    (y : GL (Fin m) k) (hy : Uni y) (g : G k m) : TranslateSupMajorant A C' (rat y * g) = TranslateSupMajorant A C' g := by
  unfold TranslateSupMajorant
  simp only [mul_assoc, GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing.invariant_rat_unipotent_of_equivariant hb 1 (A _) (hA _) y hy]

theorem invN_majorant (hb : St_base) (A : G k (m + 1) → G k m → ℂ) (C' : ℝ) (hA : ∀ o', IsUnipotentEquivariant₃ 1 (A o')) :
    GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing.IsRationalUnipotentInvariant (TranslateSupMajorant A C') :=
  GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing.rationalUnipotentInvariant_of_forall _ fun y hy g => translateSupMajorant_rat_unipotent_mul hb A C' hA y hy g

theorem l1 [AdeleTopologyProperties k] (hB : St_base) (hJ : GaugeTorusIntegralConverges) (A : G k (m + 1) → G k m → ℂ) (C' : ℝ) (hA : GgU A) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∫⁻ h, TranslateSupMajorant A C' h * ENNReal.ofReal (Real.exp (σ * lnd h)) ∂qm k m 0 < ⊤ := by
  have hl := hB.ln k
  have hbs := hB.bas k
  have hm := hB.mat (Ad k) m
  have ho := hB.om k m
  obtain ⟨r, hr⟩ := hA
  set σ : ℝ := m + |r| + 2 with hσd
  have hσ0 : 0 ≤ σ := by
    have := abs_nonneg r
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  refine ⟨σ, hσ0, ?_⟩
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
  obtain ⟨Ci, hCi⟩ := (hB.iw k m).1
  obtain ⟨M, B, hAB⟩ := hr C' (m * Ci * 2) N
  obtain ⟨B0, hB0, hmaj⟩ := hB.maj k m 0 Ci
  obtain ⟨b, -, hbd⟩ := logNormDet_bounded_on_boundedSet ho Ci
  obtain ⟨b', -, hbd'⟩ := logNormDet_bounded_on_boundedSet ho 2
  set K : ℝ := 4 ^ N * Real.exp (|r| * (2 * (Module.finrank ℚ k * Real.log 2))) with hK
  have hKp : 0 ≤ K := by positivity
  set c0 : ℝ := max B 0 * K ^ m * Real.exp (σ * (b + b')) with hc0
  have hc0p : 0 ≤ c0 := mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hKp _)) (Real.exp_pos _).le
  have hIf : ∫⁻ t, ENNReal.ofReal (Y N M e t) ∂(Measure.pi fun _ => Measure.haar) < ⊤ := hN M
  refine lt_of_le_of_lt (hmaj (fun h => TranslateSupMajorant A C' h * ENNReal.ofReal (Real.exp (σ * lnd h)))
    (fun t => ENNReal.ofReal (c0 * Y N M e t * W t))
    (((measurable_const.mul (Y_meas hbs hl N M e)).mul (W_meas hl)).ennreal_ofReal) ?_) ?_
  · intro g
    obtain ⟨y, o', t, hy, hO, eg⟩ := hCi g
    refine ⟨1, y, o', t, index_condition_zero_one, hy, hO, by rw [map_one, one_mul]; exact eg, fun c hc => ?_⟩
    have hs : TranslateSupMajorant A C' g ≤ ENNReal.ofReal (max B 0 * P N M r t) := by
      refine iSup₂_le fun o1 ho1 => iSup₂_le fun o hoC => ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖A o1 (y * dg t * (o' * o))‖ ≤ B * P N M r t := hAB o1 ho1 y t (o' * o) hy ((ho.mul Ci 2 o' hO).2 o hoC)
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
    calc TranslateSupMajorant A C' g * ENNReal.ofReal (Real.exp (σ * lnd g))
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

end GeneralLinearForms.Proofs₂.UnfoldedMajorantBound
