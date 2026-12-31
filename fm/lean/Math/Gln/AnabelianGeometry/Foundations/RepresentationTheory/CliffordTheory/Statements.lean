import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

def IsRepInvariantSubspace {k : Type} [Field k] {G : Type} [Group G] {m : ℕ}
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (W : Submodule k (Fin m → k)) : Prop :=
  ∀ g v, v ∈ W → ((U g).1 : Matrix (Fin m) (Fin m) k) *ᵥ v ∈ W

noncomputable def RepSubspaceImage {k : Type} [Field k] {G : Type} [Group G] {m : ℕ}
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (W : Submodule k (Fin m → k)) (g : G) :
    Submodule k (Fin m → k) :=
  W.map (Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k))

def IsImprimitivitySystem {k : Type} [Field k] {G : Type} [Group G] {m : ℕ}
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (K : Subgroup G)
    (W : Submodule k (Fin m → k)) : Prop :=
  W ≠ ⊥ ∧ (∀ g, g ∈ K ↔ RepSubspaceImage U W g = W) ∧ (⨆ g, RepSubspaceImage U W g) = ⊤ ∧
    iSupIndep (fun q : G ⧸ K => RepSubspaceImage U W (Quotient.out q))

def InvariantSubspaceSplitsEigenvalueSum : Prop :=
  ∀ (k : Type) [Field k] (G : Type) [Group G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (W : Submodule k (Fin m → k)),
    W ≠ ⊥ → W ≠ ⊤ → IsRepInvariantSubspace U W →
    ∃ (m₁ m₂ : ℕ) (U₁ : G →* Matrix.GeneralLinearGroup (Fin m₁) k)
        (U₂ : G →* Matrix.GeneralLinearGroup (Fin m₂) k),
        0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ = m ∧ ∀ g, tf t U g = tf t U₁ g + tf t U₂ g

def CommGroupInvariantLine : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] (m : ℕ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k), (∀ g h : G, g * h = h * g) →
    m ≤ 1 ∨ ∃ W : Submodule k (Fin m → k), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsRepInvariantSubspace U W

def NilpotentNoncentralAbelianNormal : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G], ¬ (∀ g h : G, g * h = h * g) →
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∃ a ∈ A, ∃ g : G, a * g ≠ g * a

def CliffordImprimitivitySystem : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] [Finite G] (m : ℕ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k),
    (∀ W : Submodule k (Fin m → k), IsRepInvariantSubspace U W → W = ⊥ ∨ W = ⊤) →
    ∀ A : Subgroup G, A.Normal → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (∃ a ∈ A, ∃ g : G, U a * U g ≠ U g * U a) →
    ∃ K : Subgroup G, K ≠ ⊤ ∧ ∃ W, IsImprimitivitySystem U K W

def ImprimitiveEigenvalueSumInduced : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] [Finite G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k), Good (Nat.card G) t →
    ∀ (K : Subgroup G) (W : Submodule k (Fin m → k)), IsImprimitivitySystem U K W →
    ∃ (m' : ℕ) (V : K →* Matrix.GeneralLinearGroup (Fin m') k),
      ∀ g, tf t U g = inducedClassFunction₂ K (tf t V) g

theorem nilpotentCoprimeRepCases_of_imprimitivity (hR : InvariantSubspaceSplitsEigenvalueSum) (hA : CommGroupInvariantLine) (hN : NilpotentNoncentralAbelianNormal) (hC : CliffordImprimitivitySystem) (hI : ImprimitiveEigenvalueSumInduced) :
    NilpotentCoprimeRepCases := by
  intro p _ k _ _ _ G _ _ _ m t U _ ht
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
  obtain ⟨m', V, hV⟩ := hI k G m t U ht K W hS
  exact Or.inr (Or.inr (Or.inr ⟨K, hK, m', V, hV⟩))

end GreenBrauerCharacters
end G
end PadicSections
