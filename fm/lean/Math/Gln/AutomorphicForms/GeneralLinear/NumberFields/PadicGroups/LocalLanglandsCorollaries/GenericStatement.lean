import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Statement

open NumberField Complex RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Constants)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {p : Nat.Primes} {t : K →+* PadicAlgCl p}
def Irr.Generic (π : Irr v n) (ψ : AddChar (kv v) ℂ) : Prop := ∃ W ∈ Pairs.whittakerModel π.ρ ψ, W ≠ 0

variable (ε : Constants) (par : Map v t)
def KeepsAllSupports : Prop := ∀ n (π : Irr v n) σ, Parts (par π) σ → (∀ S, π.Support S → (S.map fun ρ => par ρ.2).sum = flat σ) ∧
  ∀ m m' (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') (J : Adm v n) ℓ σ₁ σ₂, J.IsInduced h τ τ' ℓ → J.Subquotient π.toAdm → Parts (par τ) σ₁ → Parts (par τ') σ₂ → flat σ = flat σ₁ + flat σ₂
def GenericCriterion : Prop := ∀ n (π : Irr v n) μ ψ, IsStandard μ ψ → (π.Generic ψ ↔ ∃ l, π.LanglandsData True l) ∧
  ∀ β P, Factors v ε (par π * dual (par π)) β P → (π.Generic ψ ↔ (q v : ℂ) ∉ β)
def GenericLevels : Prop := ∀ m (π : Irr v (m + 1)) μ ψ β P (c : ℕ), IsStandard μ ψ → π.Generic ψ → Factors v ε (par π) β P → conductor (par π) β = c → π.HasLevel c

def OfGeneric : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a (ε : Constants) (par : Map v t),
  GoodFieldModel.GoodField K → IsLocal a ε par → KeepsAllSupports par ∧ GenericCriterion ε par ∧ GenericLevels ε par

end GeneralLinearForms.LocalBijection
