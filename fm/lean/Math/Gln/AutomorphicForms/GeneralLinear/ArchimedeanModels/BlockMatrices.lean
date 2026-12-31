import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedKernels

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def St_blk : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ),
  (∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ∃ (u : Fin 1 → Fin l → 𝕜) (y' : GL (Fin l) 𝕜), Uni y' ∧ y = hi u * bl 1 y') ∧
  (∀ t : Fin (1 + l) → 𝕜ˣ, dg t = bl (dg fun _ : Fin 1 => t i0) 1 * bl 1 (dg fun j => t (lw j))) ∧
  (∀ (h : GL (Fin l) 𝕜) (u : Fin 1 → Fin l → 𝕜), ∃ u' : Fin 1 → Fin l → 𝕜, bl (1 : GL (Fin 1) 𝕜) h * hi u = hi u' * bl 1 h) ∧
  (∀ (T : GL (Fin 1) 𝕜) (h : GL (Fin l) 𝕜), bl 1 h * bl T 1 = bl T 1 * bl 1 h) ∧
  (∀ (n : ℕ) (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y → (y * dg t).val.det = ∏ i, (t i).val) ∧
  (∀ t₀ : 𝕜ˣ, (dg fun _ : Fin 1 => t₀).val.det = t₀.val ∧ dt (dg fun _ : Fin 1 => t₀) = t₀) ∧
  ∀ (T : GL (Fin 1) 𝕜) (h : GL (Fin l) 𝕜), (bl T h).val.det = T.val.det * h.val.det

end GeneralLinearForms.ArchimedeanModels
