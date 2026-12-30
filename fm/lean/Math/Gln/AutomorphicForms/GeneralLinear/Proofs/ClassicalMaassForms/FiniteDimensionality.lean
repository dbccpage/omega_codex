import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassFiniteDimensionality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem int2 [IsFiniteMeasure (mu0 k n)] (u v : AdelicBoundedContinuous k n) : Integrable (fun g => u g * conj (v g)) (mu0 k n) := by
  have : Integrable (u * star v : AdelicBoundedContinuous k n) (mu0 k n) := BoundedContinuousFunction.integrable _ _
  exact this

theorem innerProduct_self (u : G k n → ℂ) : ip u u = ((n2 u : ℝ) : ℂ) := by
  unfold ip n2
  rw [← integral_complex_ofReal]
  congr 1
  funext g
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem main : ConverseTheoremPreliminaries.St_ker → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → GodementJacquet.St_half → GodementJacquet.OrthogonalCuspidalFamilyCardBound → ClassicalMaassForms.AnisotropicHermitianFiniteDim → ClassicalMaassForms.BoundedCuspidalSpaceFiniteDim := by
  intro hker hslz hsa2 hhalf hcnt hgs k _ _ _ _ n E hn U hU hE
  have : IsFiniteMeasure (mu0 k n) := (hslz k n hn).1
  obtain ⟨M, α, _, hα, hsup⟩ := hker k n U hU
  obtain ⟨c, hc, hh⟩ := hhalf k n M α hn hα
  obtain ⟨N, hN⟩ := hcnt k n M α c hn hα hc
  have hBz : ∀ x : E, IsBoundedAutomorphicScalarFixed (⇑(x : AdelicBoundedContinuous k n) : G k n → ℂ) := fun x =>
    ⟨(x : AdelicBoundedContinuous k n).continuous, ⟨‖(x : AdelicBoundedContinuous k n)‖, fun g => (x : AdelicBoundedContinuous k n).norm_coe_le_norm g⟩, (hE x x.2).1.1, (hE x x.2).2.1⟩
  refine hgs E (fun x y => ip (⇑(x : AdelicBoundedContinuous k n)) (⇑(y : AdelicBoundedContinuous k n))) N ?_ ?_ ?_ ?_ ?_
  · intro x y z
    show ∫ g, ((x : AdelicBoundedContinuous k n) + (y : AdelicBoundedContinuous k n)) g * conj ((z : AdelicBoundedContinuous k n) g) ∂mu0 k n = _
    unfold ip
    rw [← integral_add (int2 _ _) (int2 _ _)]
    congr 1
    funext g
    simp [add_mul]
  · intro a x z
    show ∫ g, (a • (x : AdelicBoundedContinuous k n)) g * conj ((z : AdelicBoundedContinuous k n) g) ∂mu0 k n = _
    unfold ip
    rw [← integral_const_mul]
    congr 1
    funext g
    simp [mul_assoc]
  · intro x y
    show ip _ _ = conj (ip _ _)
    unfold ip
    rw [← integral_conj]
    congr 1
    funext g
    simp [mul_comm]
  · intro x hx
    have hx' : ip (⇑(x : AdelicBoundedContinuous k n)) (⇑(x : AdelicBoundedContinuous k n)) = 0 := hx
    rw [innerProduct_self] at hx'
    have h0 : n2 (⇑(x : AdelicBoundedContinuous k n)) = 0 := by exact_mod_cast hx'
    have := (hsa2 k n (fun _ => 0) (x : AdelicBoundedContinuous k n) hn continuous_const (fun _ _ _ => rfl) (fun _ _ => rfl)
      (integrable_zero _ _ _) (hE x x.2).1.1 (hE x x.2).2.1).2.1 h0
    exact Subtype.ext this
  · intro s hs0 hso
    refine hN E s (fun x => ⇑(x : AdelicBoundedContinuous k n)) ?_ hso
    intro x hx
    refine ⟨hBz x, (hE x x.2).1, ?_, ?_⟩
    · intro h
      exact hs0 x hx (Subtype.ext (DFunLike.coe_injective h))
    · exact hh _ (hBz x) (hE x x.2).1 fun y hy => (hE x x.2).2.2 y (hsup hy)

end GeneralLinearForms.Proofs₂.MaassFiniteDimensionality
