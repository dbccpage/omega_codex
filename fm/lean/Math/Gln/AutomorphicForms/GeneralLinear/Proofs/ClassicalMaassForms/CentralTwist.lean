import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassCentralTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms

theorem det_scalar_eq_pow₂ {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal n z : GL (Fin n) A) = z ^ n := by
  ext
  simp [blockScalarDiagonal, GeneralLinearGroup.val_det_apply, Matrix.det_diagonal]

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → ReductionTheory.St_mat → TwistFixedByPositiveScalars := by
  intro hln hch _ k _ _ f
  obtain ⟨η, hη, hz, -⟩ := (hch k).1 f
  obtain ⟨u₀, hu⟩ := (hch k).2 η hη
  have hn : (f.n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 f.pos.ne'
  refine ⟨u₀ / f.n, fun x g => ?_⟩
  have hl : lnd (blockScalarDiagonal f.n (zr k x) * g) = f.n * x + lnd g := by
    rw [lnd, map_mul, (hln k).mul, det_scalar_eq_pow₂, lnd]
    congr 1
    have : ∀ m : ℕ, ln (zr k x ^ m) = m * x := by
      intro m
      induction m with
      | zero =>
        have := (hln k).mul 1 1
        rw [mul_one] at this
        simp only [pow_zero, Nat.cast_zero, zero_mul]; linarith
      | succ m ih => rw [pow_succ, (hln k).mul, ih, ((hln k).zr x).1]; push_cast; ring
    exact this _
  simp only [ClassicalMaassForms.tw]
  rw [hz, hu, hl, mul_right_comm, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  field_simp
  ring

end GeneralLinearForms.Proofs₂.MaassCentralTwist
