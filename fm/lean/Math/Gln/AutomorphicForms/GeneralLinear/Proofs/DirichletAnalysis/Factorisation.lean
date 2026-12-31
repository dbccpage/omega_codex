import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.DividingOutZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.FiniteZeroFactorisation

open Filter Complex Set Metric
open scoped Topology Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.Proofs₂.HadamardFiniteZeroFactorisation

theorem main : St_fac := by
  intro A s T hA hs
  obtain ⟨G, hG, hAG, hG0⟩ := factor (T.filter fun ρ => A ρ = 0) hA hs (fun ρ hρ => (Finset.mem_filter.1 hρ).2)
  refine ⟨G, hG, fun w => ?_, fun ρ hρ => ?_⟩
  · rw [hAG w, mul_comm]
    congr 1
    unfold ZeroProduct
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun ρ _ => ?_
    split_ifs with h
    · rfl
    · have h0 : analyticOrderAt A ρ = 0 := (hA.analyticAt ρ).analyticOrderAt_eq_zero.2 h
      have h1 : Z A ρ = 0 := by
        show analyticOrderNatAt A ρ = 0
        simp [analyticOrderNatAt, h0]
      rw [h1, pow_zero]
  · by_cases h : A ρ = 0
    · exact hG0 ρ (Or.inl (Finset.mem_filter.2 ⟨hρ, h⟩))
    · exact hG0 ρ (Or.inr h)

end GeneralLinearForms.Proofs₂.DirichletFactorisation
