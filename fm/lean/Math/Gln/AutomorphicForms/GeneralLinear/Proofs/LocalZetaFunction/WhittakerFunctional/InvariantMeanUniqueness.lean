import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.UnipotentProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.FirstBlockBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)

section gen
variable {K : Type} [NormedField K] {n : ℕ} {J : Subgroup (GL (Fin n) K)} {ν : Measure (GL (Fin n) K)}
variable {P : Type} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] [SecondCountableTopology P]

theorem uniq [SecondCountableTopology (GL (Fin n) K)] (h : IsHaarProbabilityOn J ν) (hJ : IsCompact (J : Set (GL (Fin n) K))) (m : Measure P) [IsFiniteMeasure m]
    {φ : P → GL (Fin n) K} (hφ : Continuous φ) (hm : ∀ᵐ p ∂m, φ p ∈ J)
    (hi : ∀ y ∈ J, ∀ f : GL (Fin n) K → ℂ, Continuous f → ∫ p, f (φ p * y) ∂m = ∫ p, f (φ p) ∂m)
    {θ : GL (Fin n) K → ℂ} (hθ : Continuous θ) : (m.real Set.univ : ℂ) * ∫ y, θ y ∂ν = ∫ p, θ (φ p) ∂m := by
  have := h.prob
  have hint : Integrable (Function.uncurry fun (p : P) (y : GL (Fin n) K) => θ (φ p * y)) (m.prod ν) := by
    obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn hθ.continuousOn
    refine Integrable.of_bound (hθ.comp ((hφ.comp continuous_fst).mul continuous_snd)).aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm, Measure.quasiMeasurePreserving_snd.ae h.ae] with z h1 h2
    exact hC _ (J.mul_mem h1 h2)
  have e1 : ∫ p, ∫ y, θ (φ p * y) ∂ν ∂m = (m.real Set.univ : ℂ) * ∫ y, θ y ∂ν := by
    rw [integral_congr_ae (hm.mono fun p hp => nu_left h hp θ), integral_const]; simp
  have e2 : ∫ y, ∫ p, θ (φ p * y) ∂m ∂ν = ∫ p, θ (φ p) ∂m := by
    rw [integral_congr_ae (h.ae.mono fun y hy => hi y hy θ hθ), integral_const]; simp
  rw [← e1, ← e2, integral_integral_swap hint]
end gen

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ} {r : ℤ}

def Lam (v : Pl k) (i : ℕ) (r : ℤ) : Set (Blk (i + 1) 1 → v.adicCompletion k) := {x | ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ))}

theorem Lam_pi : Lam v i r = Set.pi Set.univ fun p => Metric.closedBall 0 ((q v : ℝ) ^ (r * (p.1.2.val : ℤ))) := by
  ext x; simp [Lam]

theorem continuous_blockEmbedding₄ : Continuous (io : GL (Fin i) (v.adicCompletion k) → _) := by
  unfold io
  exact (continuous_const.mul (GeneralLinearForms.GodementJacquet.BlockPairingZetaBound.cont_bl2.comp (continuous_id.prodMk continuous_const))).mul continuous_const

variable [ProperSpace (v.adicCompletion k)] [SecondCountableTopology (v.adicCompletion k)]

theorem Lam_meas : MeasurableSet (Lam v i r) := by
  rw [Lam_pi]; exact MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

variable (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]

theorem Lam_vol (hq : 2 ≤ q v) : (Measure.pi fun _ => μ) (Lam v i r) ≠ 0 ∧ (Measure.pi fun _ => μ) (Lam v i r) < ⊤ := by
  rw [Lam_pi, Measure.pi_pi]
  exact ⟨Finset.prod_ne_zero_iff.2 fun p _ => (Metric.measure_closedBall_pos μ 0 (zpow_pos (by linarith) _)).ne',
    ENNReal.prod_lt_top fun p _ => measure_closedBall_lt_top⟩

theorem tr {z : Blk (i + 1) 1 → v.adicCompletion k} (hz : ∀ x, x ∈ Lam v i r ↔ z + x ∈ Lam v i r) (F : (Blk (i + 1) 1 → v.adicCompletion k) → ℂ) :
    ∫ x in Lam v i r, F (z + x) ∂(Measure.pi fun _ => μ) = ∫ x in Lam v i r, F x ∂(Measure.pi fun _ => μ) := by
  rw [← integral_indicator Lam_meas, ← integral_indicator Lam_meas, ← integral_add_left_eq_self ((Lam v i r).indicator F) z]
  congr 1; funext x
  by_cases hx : x ∈ Lam v i r
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hz x).1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx ((hz x).2 h)]
end GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
