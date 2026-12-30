import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerProducts.LogarithmExponential

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductLogarithm

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_q2 → GeneralLinearForms.RankinSelbergIntegrals.St_log := by
  intro h1 h2 k _ _ S γ
  have hq := (h1 k).1
  exact ⟨fun n c x h hx => part1 hq (h2 k) S γ n c x h hx, fun x hsum => part2 hq S γ x hsum⟩

end GeneralLinearForms.Proofs₂.EulerProductLogarithm
