import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.BallIndicator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.UniformlyLocallyConstant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierFinitePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def pr (x y : Mx n (v.adicCompletion k)) : v.adicCompletion k := ∑ a, ∑ b, x a b * y a b

theorem matrixPairing_add (x x' y : Mx n (v.adicCompletion k)) : pr (x + x') y = pr x y + pr x' y := by
  simp only [pr, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem pr_add_right₃ (x y y' : Mx n (v.adicCompletion k)) : pr x (y + y') = pr x y + pr x y' := by
  simp only [pr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem matrixPairing_sub_right (x y y' : Mx n (v.adicCompletion k)) : pr x (y - y') = pr x y - pr x y' := by
  simp only [pr, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem matrixPairing_single (a b : Fin n) (u : v.adicCompletion k) (y : Mx n (v.adicCompletion k)) : pr (Pi.single a (Pi.single b u)) y = u * y a b := by
  unfold pr
  rw [Finset.sum_eq_single a (fun a' _ h => by simp [Pi.single_eq_of_ne h]) (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same,
    Finset.sum_eq_single b (fun b' _ h => by simp [Pi.single_eq_of_ne h]) (fun h => absurd (Finset.mem_univ b) h), Pi.single_eq_same]
theorem norm_single (a b : Fin n) (u : v.adicCompletion k) : ‖(Pi.single a (Pi.single b u) : Mx n (v.adicCompletion k))‖ ≤ ‖u‖ := by
  rw [nle _ (norm_nonneg _)]
  intro a' b'
  by_cases h : a' = a
  · subst h
    rw [Pi.single_eq_same]
    by_cases h' : b' = b
    · subst h'; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h']; simp
  · rw [Pi.single_eq_of_ne h]; simp
theorem norm_matrixPairing_le (Bs : AdeleComponentProperties k) (x y : Mx n (v.adicCompletion k)) : ‖pr x y‖ ≤ ‖x‖ * ‖y‖ := by
  have ul : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((Bs.nrm v x).2.2 y).2
  have h0 : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun a _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun b _ => ?_
  rw [norm_mul]
  exact mul_le_mul ((nle x (norm_nonneg _)).1 le_rfl a b) ((nle y (norm_nonneg _)).1 le_rfl a b) (norm_nonneg _) (norm_nonneg _)

variable {χ : v.adicCompletion k → ℂ} {ρ : ℝ}

theorem triv (Bs : AdeleComponentProperties k) (h : Chr χ ρ) {r : ℝ} {x y : Mx n (v.adicCompletion k)} (hx : ‖x‖ ≤ r) (hr : r * ‖y‖ ≤ ρ) : χ (pr x y) = 1 :=
  h.one _ ((norm_matrixPairing_le Bs x y).trans ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans hr))

theorem nontriv (h : Chr χ ρ) {r : ℝ} {y : Mx n (v.adicCompletion k)} {a b : Fin n} {c : v.adicCompletion k} (hc : ‖c‖ ≤ r) (hy : ρ < ‖c * y a b‖) :
    ∃ x : Mx n (v.adicCompletion k), ‖x‖ ≤ r ∧ χ (pr x y) ≠ 1 := by
  obtain ⟨s, hs, hne⟩ := h.non _ hy
  refine ⟨Pi.single a (Pi.single b (c * s)), (norm_single a b _).trans ?_, ?_⟩
  · rw [norm_mul]
    calc _ ≤ r * 1 := mul_le_mul hc hs (norm_nonneg _) ((norm_nonneg _).trans hc)
      _ = r := mul_one r
  · rw [matrixPairing_single]
    rwa [mul_right_comm] at hne

theorem integral_character_closedBall (Bs : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (h : Chr χ ρ) {r : ℝ} (hr : 0 ≤ r) (y : Mx n (v.adicCompletion k)) :
    ∫ x, (if ‖x‖ ≤ r then (1 : ℂ) else 0) * χ (pr x y) ∂muM μ n n = if ∀ x : Mx n (v.adicCompletion k), ‖x‖ ≤ r → χ (pr x y) = 1 then (((muM μ n n).real (Metric.closedBall 0 r) : ℝ) : ℂ) else 0 := by
  have i0 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := inferInstance
  have i2 : (muM μ n n).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  split_ifs with hc
  · have e : (fun x : Mx n (v.adicCompletion k) => (if ‖x‖ ≤ r then (1 : ℂ) else 0) * χ (pr x y)) = (Metric.closedBall 0 r).indicator (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : ‖x‖ ≤ r
      · simp [hx, hc x hx, Set.indicator]
      · simp [hx, Set.indicator]
    rw [e, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, Complex.real_smul, mul_one]
  · push Not at hc
    obtain ⟨z, hz, hne⟩ := hc
    refine orth _ _ z _ hne fun x => ?_
    rw [matrixPairing_add, h.add]
    simp only [norm_add_le_iff_of_norm_le Bs hr hz]
    ring

theorem vol_pos [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    0 < (muM μ n n).real (Metric.closedBall (0 : Mx n (v.adicCompletion k)) r) := by
  have j0 : (Measure.pi fun _ : Fin n => μ).IsOpenPosMeasure := inferInstance
  have j1 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i1 : (muM μ n n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  have i3 : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ 0 hr).ne' (isCompact_closedBall _ _).measure_lt_top.ne

end GeneralLinearForms.Proofs₂.FourierFinitePlace
