import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.SelfDualStatement

open NumberField Filter RamanujanSelberg Matrix
open ModelCorollaries.Statement (HasMean CuspFormAnyRank)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ LawIn)
open GeneralLinearForms.Link.SatoTateComponents (Lacunary)

def St_dual : Prop := ∀ d (W : Submodule ℂ (ComplexSquareMatrix₆ d)) (B s : UnitaryMatrixGroup₂ d) (ε c : ℂ), Prim W → ε = 1 ∨ ε = -1 → B.1ᵀ = ε • B.1 → (∀ X ∈ W, Xᵀ * B.1 + B.1 * X ∈ ℂ ∙ B.1) →
  Keeps W s → s.1ᵀ * B.1 * s.1 = c • B.1 → DistinctProductsExcept c s.1.charpoly.roots → Over W B

end GeneralLinearForms.Link.SatoTateGroupIdentification
