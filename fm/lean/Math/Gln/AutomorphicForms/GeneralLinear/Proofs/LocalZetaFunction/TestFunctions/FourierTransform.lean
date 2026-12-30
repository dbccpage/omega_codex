import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.GluedTransform
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_mu → AdelicAnalysis.St_scal → AdelicAnalysis.St_avg → AdelicAnalysis.ArchimedeanFourierTransform → MatrixZetaIntegrals.BumpFourierTransformFormula → GodementJacquet.St_lcF2 → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → AdelicAnalysis.AllIdeleLogNormProperties → GluedTestFunctionFourierTransform := by
  intro hb hp _ _ havg _ hftP _ _ _ lcF _ _ _ hmodv _ hln k _ _ _ v n S T D M N a χ e ε b μ _ hA hB
  have B := hb k
  obtain ⟨b', hb'c, hdec, hP⟩ := hftP k n ε b hB
  have hvT : v ∉ T := Finset.disjoint_left.1 hA.mem.2.1 hA.mem.1
  have haN := hA.dp.1.nm.2
  have hNu : ∀ u ∉ T, ‖pv u N.val‖ = 1 := fun u hu => hA.dp.1.md.2.2 u (by simpa using hu)
  have haN' : ∀ u, ‖pv u a.val‖ * ‖pv u N.val‖ ^ 2 = 1 := fun u => by
    have := haN u
    rwa [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow] at this
  have ha : ∀ u ∉ T, ‖pv u a.val‖ ≤ 1 := fun u hu => by
    have := haN' u
    rw [hNu u hu, one_pow, mul_one] at this
    exact this.le
  refine ⟨Th' v (kp n v (M * N) (μ {x | ‖x‖ ≤ 1}).toReal) (M * N) D a b', nov B v _ _ _ _ _, meas B hp v _ _ _ _ _ hb'c, ?_, fun Ψ hΨ => ?_⟩
  · intro u hu x h0
    have huv : u ≠ v := fun e => hvT (e ▸ hu)
    have huS : u ∉ S := Finset.disjoint_right.1 hA.mem.2.1 hu
    have hMu : ‖pv u M.val‖ = 1 := hA.md.1.2.2 u (by simpa using huS)
    have hLu : ‖pv u (M * N).val‖ = ‖pv u N.val‖ := by rw [Units.val_mul, map_mul, norm_mul, hMu, one_mul]
    constructor
    · unfold ThV
      rw [if_neg]
      intro hI
      exact not_congruent_one_of_det_eq_zero B u (M * N) (by rw [hLu]; exact hA.dp.2 u hu) x h0 (hI u huv)
    · unfold Th'
      rw [if_neg]
      intro hI
      exact not_congruent_neg_scalar_of_det_eq_zero B u (M * N) a D (by rw [hLu]; exact haN' u) (by rw [hLu, hA.dif.2 u huS, mul_one]; exact hA.dp.2 u hu) x h0 (hI u huv)
  · exact piece hb hp lcF hmodv (hln k) (havg k (Fin (n * n))).haar v T D M N a b b' μ hA.dif.1 hvT ha hA.md.1.2.1 hA.md.1.1 (hA.md.2 v hA.mem.1)
      hA.dp.1.md.2.1 hA.dp.1.md.1 haN (fun u => (hB.2.2 u).1) hdec hP Ψ hΨ _ rfl

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
