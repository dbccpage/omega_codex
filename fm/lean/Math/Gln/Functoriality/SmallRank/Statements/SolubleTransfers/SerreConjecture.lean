import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg
noncomputable section
namespace SolubleTowers
abbrev ComplexAlgebraicIntegers : Type := integralClosure ℤ ℂ
section
variable {F : Type} [Field F] [NumberField F] {k : Type} [Field k]
def IsResiduallyModularParallelWeight (red : ComplexAlgebraicIntegers →+* k) (r : Gal(AlgebraicClosure F/F) →* GL (Fin 2) k) : Prop := ∃ (f : Form F) (w : ℕ), f.n = 2 ∧ 2 ≤ w ∧
  (∀ τ, HasInfinitesimalCharacter τ f.φ {((w : ℂ) - 1) / 2, (1 - (w : ℂ)) / 2}) ∧
  ∀ᶠ v : Pl F in cofinite, ∃ (α β : ℂ) (a b : ComplexAlgebraicIntegers), Sat v f.φ {α, β} ∧ (a : ℂ) = (√(q v) : ℂ) ^ (w - 1) * (α + β) ∧
    (b : ℂ) = (q v : ℂ) ^ (w - 1) * (α * β) ∧
    ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)), P.IsPrime → P.under (𝓞 F) = v.asIdeal →
      (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → (r σ).val.trace = red a ∧ (r σ).val.det = red b
end
def SerreSoluble : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [IsAlgClosed k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k) (r : Gal(AlgebraicClosure F/F) →* GL (Fin 2) k),
  IsOpen (r.ker : Set Gal(AlgebraicClosure F/F)) →
  (∀ W : Submodule k (Fin 2 → k), (∀ σ, ∀ y ∈ W, (r σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) → Group.IsSolvable r.range →
  (∀ (φ : AlgebraicClosure F →+* ℂ) c, ComplexEmbedding.IsConj φ c → (r c).val.det = -1) → IsResiduallyModularParallelWeight red r
end SolubleTowers
