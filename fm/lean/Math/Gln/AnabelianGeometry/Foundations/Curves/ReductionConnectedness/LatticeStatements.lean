import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def GaussLatticeDecomposition : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∃ a₀ : O, a₀ ≠ 0 ∧ ∃ (r : ℕ) (v : Fin r → L), LinearIndependent k₁ v ∧
      ∀ y ∈ gaussIntegralFunctions O z, (∃ u ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ u' ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹, y = u + u') →
        ∃ β ∈ gaussIntegralClosure O z, ∃ β' ∈ gaussIntegralClosureInv O z, ∃ c : Fin r → O,
          algebraMap k₁ L (a₀ : k₁) * y = β + β' + ∑ l, algebraMap k₁ L (c l : k₁) * v l

def SubspacePivotGenerators : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (O : ValuationSubring K)
    (T : Submodule K V) (r : ℕ) (v : Fin r → V), LinearIndependent K v →
    ∃ (s : ℕ) (t : Fin s → V), (∀ i, t i ∈ T) ∧ ∀ c : Fin r → O, ∑ l, (c l : K) • v l ∈ T →
      ∃ d : Fin s → O, ∑ l, (c l : K) • v l = ∑ i, (d i : K) • t i

def IntegralElementScaling : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ t : L, (t = z ∨ t = z⁻¹) → ∀ α ∈ adjoinIntegralClosure (k₁ := k₁) t,
      ∃ c : O, c ≠ 0 ∧ algebraMap k₁ L (c : k₁) * α ∈ gaussIntegralFunctions O z

end G
end PadicSections
