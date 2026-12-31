import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CompactAverages.PowerInequality
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.InvertibleMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

theorem cont_up {m n : ℕ} (h : m ≤ n) : Continuous (up (R := K) h) := by
  unfold up
  apply Continuous.units_map
  show Continuous fun g : Matrix (Fin m) (Fin m) K => (1 + inc K n m * (g - 1) * (inc K n m)ᵀ : Matrix (Fin n) (Fin n) K)
  fun_prop

def ff (a : ℝ) (κ : GL (Fin n) K) : ℝ≥0∞ := ENNReal.ofReal (bt κ) ^ (-a)

theorem measurable_averagingIntegrand (hc : Continuous (bt : GL (Fin n) K → ℝ)) (a : ℝ) : Measurable (ff a : GL (Fin n) K → ℝ≥0∞) :=
  (ENNReal.measurable_ofReal.comp hc.measurable).pow_const _

theorem avg (h2 : Lc2 Kp) (hc : Continuous (bt : GL (Fin (n + 1)) K → ℝ)) (ν : Measure (GL (Fin (n + 1)) K))
    (ν' : Measure (GL (Fin n) K)) (hν : IsHaarProbabilityOn (Kp (n + 1)) ν) (hν' : IsHaarProbabilityOn (Kp n) ν') (a : ℝ) :
    ∫⁻ κ, ff a κ ∂ν = ∫⁻ κ, ∫⁻ x, ff a (κ * up n.le_succ x) ∂ν' ∂ν := by
  have := hν.prob
  have := hν'.prob
  have hf := measurable_averagingIntegrand hc a
  have h1 : ∀ᵐ x ∂ν', ∫⁻ κ, ff a (κ * up n.le_succ x) ∂ν = ∫⁻ κ, ff a κ ∂ν := hν'.ae.mono fun x hx => by
    have e := (hν.inv _ (h2.up n x hx)).2
    conv_rhs => rw [← e]
    rw [lintegral_map hf (continuous_mul_const _).measurable]
  have h3 : Measurable (Function.uncurry fun (κ : GL (Fin (n + 1)) K) (x : GL (Fin n) K) => ff a (κ * up n.le_succ x)) :=
    hf.comp (continuous_fst.mul ((cont_up n.le_succ).comp continuous_snd)).measurable
  rw [lintegral_lintegral_swap h3.aemeasurable, lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

end GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
