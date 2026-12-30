import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BumpFunctions.InvariantConvolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.AdelicConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FixedVectorSmoothing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.GodementJacquet.RealConvolutionCuspidal (cw Cnv_cw_of_Cpt continuous_cw₃ Cu_cw_of_Cu Sat_cw_of_Sat e_eq)
open GeneralLinearForms.GodementJacquet.BumpConvolutionApproximation (rot bound lim)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem map_grA_eq_one_of_ginf_eq_one [IsTotallyReal k] (τ : k →+* ℂ) (y : G k n) (h : glInfiniteComponent y = 1) :
    GeneralLinearGroup.map (grA τ) y = 1 := by
  have h1 : ∀ a b, pinf (y.val a b) = (1 : Matrix (Fin n) (Fin n) (EE k)) a b := by
    intro a b
    have := congrArg (fun z : GL (Fin n) (EE k) => z.val a b) h
    simpa [glInfiniteComponent] using this
  apply Units.ext
  ext a b
  have : (GeneralLinearGroup.map (grA τ) y).val a b = grA τ (y.val a b) := rfl
  rw [this]
  simp only [grA, RingHom.comp_apply, h1 a b]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem ginf_eq_one_of_near (M : (Ad k)ˣ) (y : G k n) (h : Near Set.univ 0 M y) : glInfiniteComponent y = 1 := by
  apply Units.ext
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h.1)

theorem cw_mul_left_equivariant [AdeleTopologyProperties k] {j : GL (Fin n) ℝ →* G k n} {β : Mx n ℝ → ℂ} {Φ : G k n → ℂ} {z : G k n} {c : ℂ}
    (h : ∀ g, Φ (z * g) = c * Φ g) (g : G k n) : cw j β Φ (z * g) = c * cw j β Φ g := by
  unfold cw
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, h]

theorem cw_mul_right_invariant [AdeleTopologyProperties k] {j : GL (Fin n) ℝ →* G k n} {β : Mx n ℝ → ℂ} {Φ : G k n → ℂ} {y : G k n}
    (hc : ∀ x, y * j x = j x * y) (h : ∀ g, Φ (g * y) = Φ g) (g : G k n) : cw j β Φ (g * y) = cw j β Φ g := by
  unfold cw
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, hc]
  rw [← mul_assoc, h]

end GeneralLinearForms.Proofs₂.FixedVectorSmoothing
