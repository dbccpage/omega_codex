import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Statement
open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
def along {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] (x : E →+* F) (δ : Sys E) : Sys F := letI := x.toAlgebra; res F δ
def Mackey : Prop := ∀ (K E N : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N] [IsGalois K N],
  Nonempty (E →ₐ[K] N) → ∀ δ : Sys E, IsWeaklyAutomorphic δ → (IsCuspidalSystem (automorphicInduction K E δ) ↔ IsCuspidalSystem δ ∧ ∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x ≠ y → x.fieldRange ⊔ y.fieldRange = ⊤ →
    ¬ ∃ α, Member α (along x.toRingHom δ) ∧ Member α (along y.toRingHom δ))
def Products : Prop := ∀ (K : Type) [Field K] [NumberField K] (γ γ' : Sys K), IsCuspidalSystem γ → IsCuspidalSystem γ' →
  ((IsCuspidalSystem fun v => ten (γ v) (γ' v)) ↔ ∀ α, Member α (tensorDualSystem γ) → Member α (tensorDualSystem γ') → α =ᶠ[cofinite] ch 1)
def JoinMackey : Prop := AdelicTransferComparison.Transfers → Mackey ∧ Products
end GeneralLinearForms.Cuspidal
