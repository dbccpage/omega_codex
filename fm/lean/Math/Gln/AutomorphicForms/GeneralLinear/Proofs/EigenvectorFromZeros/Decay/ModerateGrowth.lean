import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.ArchimedeanConvolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.WeightedIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.StripFamilyStep
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DecayConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le lint intg)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem wInt (ν : Measure (GL (Fin (m + 1)) (EE k))) {r : ℕ} {κ : GL (Fin (m + 1)) (EE k) → ℂ}
    (hκ : Measurable κ) (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) :
    Integrable (fun x => nm x ^ r * ‖κ x‖) ν := by
  refine ⟨((GeneralLinearForms.Proofs₂.WeightedL1Norm.matrixSize_continuous.measurable.pow_const r).mul hκ.norm).aestronglyMeasurable, ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hfin
  rw [enorm_mul, enorm_norm, Real.enorm_of_nonneg (pow_nonneg (GeneralLinearForms.Proofs₂.WeightedL1Norm.zero_le_matrixSize x) r), mul_comm]

theorem c_nonneg (ht : St_ht) {F : G k (m + 1) → ℂ} {C : ℝ} {r : ℕ} (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) : 0 ≤ C := by
  have h1 := (norm_nonneg _).trans (hb 1)
  have h2 : 0 < hh (1 : G k (m + 1)) ^ r := pow_pos (lt_of_lt_of_le one_pos ((ht k (m + 1)).one 1).1) _
  exact nonneg_of_mul_nonneg_left h1 h2

theorem norm_archConvolution_le (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) {r : ℕ} {κ : GL (Fin (m + 1)) (EE k) → ℂ}
    (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) {F : G k (m + 1) → ℂ} {C : ℝ}
    (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (g : G k (m + 1)) :
    ‖cvE ν κ F g‖ ≤ 2 ^ r * (∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν).toReal * C * hh g ^ r := by
  have h0 := ((ht k (m + 1)).one g).1
  have hA : 0 ≤ |C| * (2 * hh g) ^ r := mul_nonneg (abs_nonneg C) (pow_nonneg (by linarith) r)
  have b1 := (enorm_integral_le_lintegral_enorm _).trans (lint ht ν hb g κ)
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hA, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA ENNReal.toReal_nonneg)] at b1
  refine b1.trans (le_of_eq ?_)
  rw [abs_of_nonneg (c_nonneg ht hb), mul_pow]; ring

theorem continuous_archConvolution [AdeleTopologyProperties k] (hc : St_cmp) (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) {r : ℕ}
    {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ)
    (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) {F : G k (m + 1) → ℂ} {C : ℝ} (hF : Continuous F)
    (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) : Continuous (cvE ν κ F) := by
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  refine continuousAt_of_dominated (bound := fun a => |C| * (2 * (hh g0 + 1)) ^ r * (nm a ^ r * ‖κ a‖))
    (Eventually.of_forall fun g => (intg hc ht ν hF hb g hκ hfin).1) ?_ ((wInt ν hκ hfin).const_mul _)
    (Eventually.of_forall fun a => ((hF.comp (continuous_id.mul continuous_const)).mul continuous_const).continuousAt)
  have ev : ∀ᶠ g in 𝓝 g0, hh g < hh g0 + 1 :=
    (ht k (m + 1)).cont.continuousAt.eventually (gt_mem_nhds (by linarith))
  refine ev.mono fun g hg => Eventually.of_forall fun a => ?_
  have h0 := ((ht k (m + 1)).one g).1
  rw [norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_apply_mul_archimedean_le ht hb g a).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (GeneralLinearForms.Proofs₂.WeightedL1Norm.zero_le_matrixSize a) r)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) r) (abs_nonneg C)

variable [AdeleTopologyProperties k]

theorem moderateGrowth_step (hp : St_psi) (hbx : St_box) (ha : St_avg) (ht : St_ht) (c : k) (p : ℕ) {r : ℕ} {F : G k (m + 1) → ℂ}
    (h : HasModerateGrowthOfOrder r F) : HasModerateGrowthOfOrder r (step c p F) := by
  obtain ⟨hF, C, hb⟩ := h
  obtain ⟨K, hK⟩ := GeneralLinearForms.Proofs₂.HolomorphicFourierStep.hcol (k := k) (n := m + 1) hbx ht p
  have A := ha k (Fin p)
  have := A.prob
  have hmem : ∀ᵐ x ∂((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)), x ∈ (Set.univ.pi fun _ : Fin p => D0 k) :=
    ae_restrict_mem₀ A.dom.nullMeasurableSet
  refine ⟨GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.step_cont' hp ha c p hF, C * K ^ r, fun g => ?_⟩
  have hbd : ∀ x ∈ (Set.univ.pi fun _ : Fin p => D0 k),
      ‖F (RankinSelbergDefinitions.col p x * g) * conj (psi (algebraMap k _ c * lastEntry x))‖ ≤ C * K ^ r * hh g ^ r := by
    intro x hx
    rw [norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one]
    refine (hb _).trans ?_
    rw [mul_assoc, ← mul_pow]
    have h0 : 0 ≤ hh (RankinSelbergDefinitions.col p x * g) := le_trans zero_le_one ((ht k (m + 1)).one _).1
    have h1 : 0 ≤ hh g := le_trans zero_le_one ((ht k (m + 1)).one _).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0
      ((((ht k (m + 1)).one _).2.2.2 g).trans (mul_le_mul_of_nonneg_right (hK x hx) h1)) _) (c_nonneg ht hb)
  have := norm_integral_le_of_norm_le_const (hmem.mono fun x hx => hbd x hx)
  simpa [step, avg] using this

end GeneralLinearForms.Proofs₂.DecayConvolution
