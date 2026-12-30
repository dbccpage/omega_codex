import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem lz0 (L : List (ℤ × ℂ)) : ShiftedAlongLine L (L.map fun _ => (0 : ℂ)) 0 = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have : ShiftedAlongLine (x :: L) ((x :: L).map fun _ => (0 : ℂ)) 0 = (x.1, x.2 + 0 * 0) :: ShiftedAlongLine L (L.map fun _ => (0 : ℂ)) 0 := rfl
    rw [this, ih]; simp

theorem finiteOrder_const₂ (u : ℂ) : IsEntireFiniteOrderInStrips fun _ => u := by
  refine ⟨differentiable_const _, fun A => ⟨‖u‖, 0, fun s _ => ?_⟩⟩
  have : (1 : ℝ) ≤ Real.exp ((1 + ‖s‖) ^ (0 : ℝ)) := Real.one_le_exp (by positivity)
  nlinarith [norm_nonneg u]

theorem main : GammaIdentityUniformInShifts → ArchimedeanRankinSelberg.St_gam := by
  intro h L X p h1 h2
  obtain ⟨u, hu, H⟩ := h L X p h1 h2
  refine ⟨fun _ => u, finiteOrder_const₂ u, finiteOrder_const₂ u⁻¹, fun _ => hu, fun s => ?_⟩
  have := H (L.map fun _ => (0 : ℂ)) 0 s (by simp)
  rwa [lz0] at this

end GeneralLinearForms.Proofs₂.GammaFactorTheorem
