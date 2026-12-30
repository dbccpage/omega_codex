import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CofinalTensorProducts
import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {k : Type} [Field k] [NumberField k] (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ))
structure ArchimedeanParameterAssignment : Prop where
  same : ∀ f g, Same f g → P f = P g
  re : ∀ f τ, Eigen f → (P f τ).card = f.n ∧ (∀ x ∈ P f τ, |x.2.re| < 1 / 2) ∧
    (P f τ).map (fun x => (-x.1, x.2)) = P f (ComplexEmbedding.conjugate τ) ∧
    (P f τ).map (fun x => (x.1, -conj x.2)) = P f τ ∧ ∀ l, HasInfinitesimalCharacter τ f.φ l → l = pR (P f τ)
  vec : ∀ f S a, Par f S a → ∃ g : Form k, Par g S a ∧ ∀ τ, ∃ l, HasInfinitesimalCharacter τ g.φ l
  dual : ∀ f g τ, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map (·⁻¹))) → P g τ = (P f τ).map fun x => -x
  det : ∀ f g τ, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ {a.prod}) → P g τ = {(P f τ).sum}
end

end GeneralLinearForms.GodementJacquet
