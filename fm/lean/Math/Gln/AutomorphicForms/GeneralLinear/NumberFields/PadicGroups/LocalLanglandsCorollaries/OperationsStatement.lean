import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericStatement

open NumberField Complex RamanujanSelberg Matrix
open scoped Kronecker

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Weil Constants)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p}
variable (t) in
structure Operations : Prop where
  dual n (D : WeilDeligne n t) : ∃ E : WeilDeligne n t, (∀ w, E.r w = (D.r w⁻¹)ᵀ) ∧ E.N = -D.Nᵀ ∧ E.weilDeligneCharacter = dual D.weilDeligneCharacter
  sum n m (D : WeilDeligne n t) (D' : WeilDeligne m t) : ∃ E : WeilDeligne (n + m) t, (∀ w, E.r w = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (D.r w) 0 0 (D'.r w))) ∧
    E.N = reindex finSumFinEquiv finSumFinEquiv (fromBlocks D.N 0 0 D'.N) ∧ E.weilDeligneCharacter = D.weilDeligneCharacter + D'.weilDeligneCharacter
  product n m (D : WeilDeligne n t) (D' : WeilDeligne m t) : ∃ E : WeilDeligne (n * m) t, (∀ w, E.r w = reindex finProdFinEquiv finProdFinEquiv (D.r w ⊗ₖ D'.r w)) ∧
    E.N = reindex finProdFinEquiv finProdFinEquiv (D.N ⊗ₖ 1 + 1 ⊗ₖ D'.N) ∧ E.weilDeligneCharacter = D.weilDeligneCharacter * D'.weilDeligneCharacter

def Alike (ρ ρ' : Σ d, Irr v d) : Prop := ∃ h : ρ.1 = ρ'.1, (h ▸ ρ.2).Iso ρ'.2
structure Determined (a : Weil t →ₜ* (kv v)ˣ) : Prop where
  onto : Function.Surjective fun g : CompletionLanglandsSubgroup t => a (toWeil g)
  global n (π : Irr v n) : π.Discrete → ∃ γ, π.Global γ
  data (l : List (Piece v)) : l ≠ [] → (∀ d ∈ l, d.τ.Tempered) → l.Pairwise (·.x < ·.x) → ∃ π : Irr v (l.map (·.n)).sum, π.LanglandsData False l
  data_unique n (π π' : Irr v n) l l' : π.LanglandsData False l → π'.LanglandsData False l' → (π.Iso π' ↔ List.Forall₂ (fun d e => d.x = e.x ∧ Alike ⟨d.n, d.τ⟩ ⟨e.n, e.τ⟩) l l')
  segment d (ρ : Irr v d) k : ρ.Supercuspidal → (∃ π : Irr v ((k + 1) * d), ρ.Segment k π) ∧ ∀ n (π : Irr v n), ρ.Segment k π → ∃ (π₀ : Irr v n) (x : ℝ), π₀.Discrete ∧ π₀.Twist π (absPow x)
  support n (π : Irr v n) S S' : π.Support S → π.Support S' → Multiset.Rel Alike S S'
  whittaker n (π : Irr v n) μ ψ δ : WeightedShifting.IsSelfDual μ ψ δ → (∀ l, π.LanglandsData False l → (π.Generic ψ ↔ π.LanglandsData True l)) ∧
    ∃ Λ : Module.Dual ℂ π.V, ∀ Λ' : Module.Dual ℂ π.V, (∀ u x, Uni u → Λ' (π.ρ u x) = ψ (sup 0 u) * Λ' x) ↔ ∃ c : ℂ, Λ' = c • Λ
  measure μ ψ (c : (kv v)ˣ) : IsStandard μ ψ → ∃ μ' δ, WeightedShifting.IsSelfDual μ' (ψ.mulShift c.val) δ
  standard n (π : Irr v n) μ ψ δ β₁ β₁' P₁ β₂ β₂' P₂ : WeightedShifting.IsSelfDual μ ψ δ → (0 : ℂ) ∉ β₁ + β₁' + β₂ + β₂' → π.StandardFactors μ ψ β₁ β₁' P₁ → π.StandardFactors μ ψ β₂ β₂' P₂ → β₁ = β₂ ∧ β₁' = β₂' ∧ P₁ = P₂
  rankin n m (le : m ≤ n) (π : Irr v n) (π' : Irr v m) μ ψ ϖ β₁ P₁ β₂ P₂ : (0 : ℂ) ∉ β₁ + β₂ → π.Rankin μ ψ ϖ le π' β₁ P₁ → π.Rankin μ ψ ϖ le π' β₂ P₂ → β₁ = β₂ ∧ P₁ = P₂

def Complements : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a (ε : Constants) (par : Map v t),
  GoodFieldModel.GoodField K → IsLocal a ε par → Operations t ∧ Determined a

end GeneralLinearForms.LocalBijection
