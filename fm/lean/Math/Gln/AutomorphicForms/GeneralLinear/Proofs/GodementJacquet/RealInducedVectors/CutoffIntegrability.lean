import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.TranslationContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {n : ℕ}

theorem isOpen_U : IsOpen {x : Mx n ℝ | IsUnit (of x)} := by
  have : {x : Mx n ℝ | IsUnit (of x)} = {x | (of x).det ≠ 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [this]
  have hc : Continuous fun x : Mx n ℝ => of x := continuous_id
  exact isOpen_ne_fun hc.matrix_det continuous_const

theorem cutoff_eq_zero_of_not_isUnit {β : Mx n ℝ → ℂ} (hβ : Cpt β) {x : Mx n ℝ} (hx : ¬ IsUnit (of x)) : β x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hβ.2.2 h)

theorem extendByZero_mul_cutoff {β : Mx n ℝ → ℂ} (hβ : Cpt β) (F : GL (Fin n) ℝ → ℂ) (x : Mx n ℝ) :
    ex0 F x * β x = β x * F (un x) := by
  by_cases hx : IsUnit (of x)
  · rw [ex0, dif_pos hx, mul_comm]; congr 2; simp [un, hx]
  · rw [ex0, dif_neg hx, cutoff_eq_zero_of_not_isUnit hβ hx]; simp

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem cont_cut {β : Mx n ℝ → ℂ} (hβ : Cpt β) {F : GL (Fin n) ℝ → E'} (hF : Continuous F) :
    Continuous fun x => β x • F (un x) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ tsupport β
  · have hU : {x : Mx n ℝ | IsUnit (of x)} ∈ 𝓝 x := isOpen_U.mem_nhds (hβ.2.2 hx)
    exact (hβ.1.continuousAt).smul ((hF.comp_continuousOn continuousOn_toUnit).continuousAt hU)
  · have h0 : β =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have : (fun x => β x • F (un x)) =ᶠ[𝓝 x] fun _ => (0 : E') := h0.mono fun y hy => by simp [hy]
    exact (continuousAt_const (y := (0 : E'))).congr this.symm

theorem hasCompactSupport_cutoff_smul {β : Mx n ℝ → ℂ} (hβ : Cpt β) (F : GL (Fin n) ℝ → E') :
    HasCompactSupport fun x => β x • F (un x) :=
  hβ.2.1.smul_right (f' := fun x => F (un x))

instance fmc : IsFiniteMeasureOnCompacts (muM (volume : Measure ℝ) n n) := by
  unfold muM; infer_instance

theorem int_cut {β : Mx n ℝ → ℂ} (hβ : Cpt β) {F : GL (Fin n) ℝ → E'} (hF : Continuous F) :
    Integrable (fun x => β x • F (un x)) (muM volume n n) :=
  (cont_cut hβ hF).integrable_of_hasCompactSupport (hasCompactSupport_cutoff_smul hβ F)

end GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
