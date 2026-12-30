import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

def ImprimitiveEigenvalueSumInducedCoprime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (G : Type) [Group G] [Finite G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k), ¬ p ∣ Nat.card G → Good (Nat.card G) t →
    ∀ (K : Subgroup G) (W : Submodule k (Fin m → k)), IsImprimitivitySystem U K W →
    ∃ (m' : ℕ) (V : K →* Matrix.GeneralLinearGroup (Fin m') k),
      ∀ g, tf t U g = inducedClassFunction₂ K (tf t V) g

theorem nilpotentCoprimeRepCases_of_imprimitivity_coprime (hR : InvariantSubspaceSplitsEigenvalueSum) (hA : CommGroupInvariantLine) (hN : NilpotentNoncentralAbelianNormal) (hC : CliffordImprimitivitySystem) (hI : ImprimitiveEigenvalueSumInducedCoprime) :
    NilpotentCoprimeRepCases := by
  intro p _ k _ _ _ G _ _ _ m t U hp ht
  classical
  by_cases hm : m ≤ 1
  · exact Or.inl hm
  by_cases hW : ∃ W : Submodule k (Fin m → k), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsRepInvariantSubspace U W
  · obtain ⟨W, h1, h2, h3⟩ := hW
    exact Or.inr (Or.inl (hR k G m t U W h1 h2 h3))
  have hirr : ∀ W : Submodule k (Fin m → k), IsRepInvariantSubspace U W → W = ⊥ ∨ W = ⊤ := by
    intro W hW'
    by_contra hc
    push Not at hc
    exact hW ⟨W, hc.1, hc.2, hW'⟩
  by_cases hk : U.ker ≠ ⊥
  · exact Or.inr (Or.inr (Or.inl hk))
  push Not at hk
  by_cases hab : ∀ g h : G, g * h = h * g
  · rcases hA k G m U hab with h | h
    · exact absurd h hm
    · exact absurd h hW
  obtain ⟨A, hAn, hAc, a, ha, g, hg⟩ := hN G hab
  have hU : ∃ a ∈ A, ∃ g : G, U a * U g ≠ U g * U a := by
    refine ⟨a, ha, g, ?_⟩
    intro he
    apply hg
    have hinj : Function.Injective U := (MonoidHom.ker_eq_bot_iff U).1 hk
    apply hinj
    simpa [map_mul] using he
  obtain ⟨K, hK, W, hS⟩ := hC k G m U hirr A hAn hAc hU
  obtain ⟨m', V, hV⟩ := hI p k G m t U hp ht K W hS
  exact Or.inr (Or.inr (Or.inr ⟨K, hK, m', V, hV⟩))

end GreenBrauerCharacters
end G
end PadicSections
