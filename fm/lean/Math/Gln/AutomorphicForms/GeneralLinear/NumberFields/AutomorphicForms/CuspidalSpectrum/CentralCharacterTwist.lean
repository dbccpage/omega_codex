import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Defs
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

theorem exists_u (hn : 0 < n) (hη : IsUnitary η) : ∃ u : ℝ, ∀ f : G k n → ℂ, Central η f → IsPositiveScalarInvariant (tw u f) := by
  have hln := adelic_analysis_logarithm_statement k
  obtain ⟨u₀, hu⟩ := (adelic_analysis_character_statement k).2 η hη.chr
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨u₀ / n, fun f hz x g => ?_⟩
  have hl : RankinSelbergDefinitions.lnd (blockScalarDiagonal n (RankinSelbergDefinitions.zr k x) * g) = n * x + RankinSelbergDefinitions.lnd g := by
    rw [RankinSelbergDefinitions.lnd, map_mul, hln.mul, Proofs₂.MaassCentralTwist.det_scalar_eq_pow₂, RankinSelbergDefinitions.lnd]
    congr 1
    have : ∀ m : ℕ, RankinSelbergDefinitions.ln (RankinSelbergDefinitions.zr k x ^ m) = m * x := by
      intro m
      induction m with
      | zero =>
        have := hln.mul 1 1
        rw [mul_one] at this
        simp only [pow_zero, Nat.cast_zero, zero_mul]; linarith
      | succ m ih => rw [pow_succ, hln.mul, ih, (hln.zr x).1]; push_cast; ring
    exact this _
  simp only [ClassicalMaassForms.tw]
  rw [hz, hu, hl, mul_right_comm, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  field_simp
  ring
end GeneralLinearForms.Spectrum
