import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.WeightSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.PrincipalSeriesCalculus

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Main.Top
namespace Mean
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {ν : Measure (GL (Fin n) ℝ)} {j : GL (Fin n) ℝ →* G k n} {w : GL (Fin n) ℝ → ℂ} {F : G k n → ℂ} {B C : ℝ}

variable (ν j w F) in
def mw (g : G k n) : ℂ := ∫ o, w o * F (g * j o) ∂ν

theorem norm_mul_le_of_bounds (hb : ∀ g, ‖F g‖ ≤ C) {z : ℂ} (ho : ‖z‖ ≤ B) (g : G k n) : ‖z * F g‖ ≤ B * C :=
  (norm_mul _ _).trans_le (mul_le_mul ho (hb g) (norm_nonneg _) ((norm_nonneg _).trans ho))

variable [IsProbabilityMeasure ν] (hj : Continuous j) (hw : Continuous w) (h2 : ∀ᵐ o ∂ν, ‖w o‖ ≤ B) (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C)
include h2 hb
theorem norm_weightedMean_le (g : G k n) : ‖mw ν j w F g‖ ≤ B * C := by
  simpa [mw] using norm_integral_le_of_norm_le_const (h2.mono fun o ho => norm_mul_le_of_bounds hb ho (g * j o))

include hj hw hF
theorem cont : Continuous (mw ν j w F) :=
  have : FirstCountableTopology (G k n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  continuous_of_dominated (bound := fun _ => B * C) (fun _ => (hw.mul (hF.comp (continuous_const.mul hj))).aestronglyMeasurable)
    (fun _ => h2.mono fun _ ho => norm_mul_le_of_bounds hb ho _) (integrable_const _) (.of_forall fun _ => continuous_const.mul (hF.comp (continuous_id.mul continuous_const)))

theorem swap {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (α : Measure Y) [IsFiniteMeasure α] {u : Y → G k n} (hu : Continuous u)
    {χ : Y → ℂ} (hχ : Continuous χ) (h1 : ∀ x, ‖χ x‖ ≤ 1) (g : G k n) :
    ∫ x, mw ν j w F (u x * g) * χ x ∂α = ∫ o, w o * ∫ x, F (u x * (g * j o)) * χ x ∂α ∂ν := by
  simp only [mw, ← integral_mul_const, ← integral_const_mul, ← mul_assoc]
  refine integral_integral_swap (.of_bound (Continuous.measurable ?_).aestronglyMeasurable (B * C) ((Measure.quasiMeasurePreserving_snd.ae h2).mono fun q hq => ?_))
  · exact ((hw.comp continuous_snd).mul (hF.comp (((hu.comp continuous_fst).mul continuous_const).mul (hj.comp continuous_snd)))).mul (hχ.comp continuous_fst)
  · exact (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (h1 _)).trans (norm_mul_le_of_bounds hb hq _))

theorem fourierCoefficient_weightedMean (c : k) (l : ℕ) : Continuous (coF c F l) ∧ (∀ g, ‖coF c F l g‖ ≤ C) ∧ coF c (mw ν j w F) l = mw ν j w (coF c F l) := by
  induction l with
  | zero => exact ⟨hF, hb, rfl⟩
  | succ l ih =>
    have n1 : ∀ x : Fin (n - 1 - l) → Ad k, ‖conj (psi (algebraMap k _ c * lastEntry x))‖ = 1 := fun x => by rw [RCLike.norm_conj, (adelic_analysis_additive_character k).2.1]
    refine ⟨Proofs₂.FourierCoefficientContinuity.step_cont' adelic_analysis_additive_character adelicAnalysis_average_holds c _ ih.1, fun g => (adelicAnalysis_average_holds k _).le _ C fun x => ?_, ?_⟩
    · rw [norm_mul, n1, mul_one]; exact ih.2.1 _
    · have := (adelicAnalysis_average_holds k (Fin (n - 1 - l))).prob
      show step c _ (coF c (mw ν j w F) l) = _
      rw [ih.2.2]
      exact funext (swap hj hw h2 ih.1 ih.2.1 _ Proofs₂.FourierCoefficientFourthPart.cont_col (Proofs₂.HolomorphicFourierStep.cont_chi adelic_analysis_additive_character c _) fun x => (n1 x).le)

theorem cu (hc : IsCuspidalFunction₂ F) : IsCuspidalFunction₂ (mw ν j w F) := by
  refine ⟨fun γ g hγ => by simp only [mw, mul_assoc, hc.1 γ _ hγ], fun r h0 hr g => ?_⟩
  let _ : MeasurableSpace (Blk n r → Ad k) := .pi
  have := (adelicAnalysis_average_holds k (Blk n r)).prob
  have e := swap hj hw h2 hF hb ((muP k (Blk n r)).restrict (Set.univ.pi fun _ => D0 k)) (Proofs₂.FourierCoefficientFourthPart.cont_uni (k := k) (n := n) (i := r))
    (χ := fun _ => 1) continuous_const (fun _ => by simp) g
  have h := hc.2 r h0 hr
  unfold avg at h ⊢
  simpa only [mul_one, h, mul_zero, integral_zero] using e

end Mean
end GeneralLinearForms.Least
