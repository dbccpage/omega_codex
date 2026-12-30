import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.UnipotentCoefficientColumns
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientIteration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices (mirabolicChain_of_unipotent sup_one)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂
open GeneralLinearForms.Proofs₂.FourierCoefficientContinuity

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → UnipotentFixedCoefficientProperties := by
  intro hψ' ha hm h1 k _ _ _ n c Φ hΦc hΦ
  have hψ := ps_of hψ' k
  have C := h1 k n c
  have key : ∀ d p, n ≤ p + 1 + d → Continuous (co c p Φ) ∧ IsInvariantRationalUnipotentFromRow 0 (co c p Φ) ∧
      ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → co c p Φ (y * g) = psi (algebraMap k _ c * sup p y) * co c p Φ g := by
    intro d
    induction d with
    | zero =>
      intro p hp
      rw [C.top p Φ hp]
      refine ⟨hΦc, hΦ, fun y g hy => ?_⟩
      have : y = 1 := (((hm (Ad k) n).z0 y).2.2.2.1).1 ⟨hy.1, fun a b _ hne => hy.2 a b (by have := b.2; omega) hne⟩
      rw [this, sup_one, mul_zero, hψ.zero, one_mul, one_mul]
    | succ d ih =>
      intro p hp
      by_cases hpn : n ≤ p + 1
      · exact ih p (by omega)
      · obtain ⟨i0, i1, i2⟩ := ih (p + 1) (by omega)
        have e : co c p Φ = step c (p + 1) (co c (p + 1) Φ) := C.step (p + 1) Φ (Nat.succ_pos p) (by omega)
        rw [e]
        exact ⟨step_cont' hψ' ha c _ i0,
          invariant_fourierStep_of_equivariant hψ ha hm c (Nat.succ_pos p) (by omega) le_rfl (Nat.zero_le _) i0 i1 i2,
          fun y g hy => equi'' hψ ha hm c (Nat.succ_pos p) (by omega) i0 i1 i2 y g hy⟩
  intro p
  exact key n p (by omega)

end GeneralLinearForms.Proofs₂.FourierCoefficientIteration
