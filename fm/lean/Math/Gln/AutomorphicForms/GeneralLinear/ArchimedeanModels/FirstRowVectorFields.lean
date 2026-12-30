import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ModerateGrowth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def FirstRowFieldsOnWhittakerFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (c : 𝕜) (V : GL (Fin (1 + l)) 𝕜 → ℂ), (∀ y g : GL (Fin (1 + l)) 𝕜, Uni y → V (y * g) = ek (c * sup 0 y) * V g) →
  ∀ (b : Fin l) (t : 𝕜ˣ), elementaryLieDerivative (MonoidHom.id _) i0 (lw b) V (a1 t) = if b.val = 0 then 2 * Real.pi * I * cc (c * t.val) * V (a1 t) else 0
def UpperBlockRestrictionSmooth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (Λ : GL (Fin (1 + l)) 𝕜 → ℂ), SmoothAt (MonoidHom.id _) Λ → SmoothAt (MonoidHom.id _) (fun h : GL (Fin 1) 𝕜 => Λ (bl h 1)) ∧
  ∀ (β : Bool) (h : GL (Fin 1) 𝕜), fld (0, 0, β) (fun h : GL (Fin 1) 𝕜 => Λ (bl h 1)) h = fld (i0, i0, β) Λ (bl h 1)

end GeneralLinearForms.ArchimedeanModels
