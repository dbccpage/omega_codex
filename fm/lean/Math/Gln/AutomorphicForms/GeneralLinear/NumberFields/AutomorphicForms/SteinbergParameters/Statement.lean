import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Defs
import Gln.GaussianModel.SteinbergForms.TrueCovers.Statement.Covers

open NumberField IsDedekindDomain Filter RamanujanSelberg

namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable (k : Type) [Field k] [NumberField k]

def SteinbergFormsAreParameters : Prop := Biquadratic k → ∀ n ≥ 3, {ℓ : ℕ | ℓ.Prime ∧ (∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → q v = ℓ) ∧ ∀ α : Pl k → Fin n → ℂ, Test n ℓ α →
  (∃ β, SteinbergForms.Statement.OnAlgebra β ∧ ∀ᶠ v in cofinite, β v = Finset.univ.val.map (α v)) ∧
    SteinbergForms.Statement.IsIrreducibleCover fun v => Finset.univ.val.map (α v)}.Infinite

end GeneralLinearForms.JacquetLanglandsSteinberg
