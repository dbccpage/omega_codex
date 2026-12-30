import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Variety
variable {K : Type} [Field K] [NumberField K] (X : Variety K)

def CountsAt (v : Pl K) (α : ℕ → Multiset ℂ) : Prop := (∀ j, ∀ a ∈ α j, ‖a‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) ∧
  ∀ (F : Type) [Field F] [Finite F] (φ : 𝓞 K →+* F) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card F = Ideal.absNorm v.asIdeal ^ m →
    ((X.points φ).ncard : ℂ) = ∑ j ∈ Finset.range (2 * X.d + 1), (-1) ^ j * powerSum m (α j)
def Counts (α : Pl K → ℕ → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, X.CountsAt v (α v)
def normalised (α : Pl K → ℕ → Multiset ℂ) (j : ℕ) (v : Pl K) : Multiset ℂ := (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))
def OfVariety (a : Pl K → Multiset ℂ) : Prop := ∃ (X : Variety K) (α : Pl K → ℕ → Multiset ℂ) (j : ℕ), X.Counts α ∧ j ≤ 2 * X.d ∧ a = normalised α j

end GeneralLinearForms.MainStatements₂.Variety
