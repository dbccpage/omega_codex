import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralsMain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : St_c3 → ArchimedeanWhittakerIntegrals.St_q3 → St_s2 → St_P3 := by
  intro hc3 hq3 hs2 𝕜 _ _ _ μ hSD n W kL kR hW hkL hkR hFE j hj a g
  have hμ := hSD.1
  have key : ∀ j, j + 2 ≤ n → ∀ (a : 𝕜ˣ) (g : GL (Fin n) 𝕜),
      ∫ p, L3 W kL a g j p ∂μ.prod (Measure.pi fun _ => μ) = ∫ p, R3 W kR a g j p ∂μ.prod (Measure.pi fun _ => μ) := by
    intro j
    induction j with
    | zero => intro h a g; exact hq3 𝕜 μ hSD n W kL kR (by omega) hW hkL hkR hFE a g
    | succ j ih => intro h a g; exact hs2 𝕜 μ hSD n W kL kR hW hkL hkR j (by omega) (ih (by omega)) a g
  exact ⟨((hc3 𝕜 μ hμ n 1 W kL hW hkL j hj a).1 g).1, ((hc3 𝕜 μ hμ n 1 W kR hW hkR j hj a).1 g).2, key j hj a g⟩

end GeneralLinearForms.Proofs₂.UnipotentIntegralsMain
