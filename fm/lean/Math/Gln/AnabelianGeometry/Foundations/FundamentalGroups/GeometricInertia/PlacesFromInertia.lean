import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtension

noncomputable section

namespace PadicSections
namespace G

abbrev proLNontrivialPlace (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Type :=
  {W : ValuationSubring (proL ka K l) // W ≠ ⊤}

def glAct {ka K : Type} [Finite ka] [Field K] {l : ℕ} (σ : proLGeometricGroup ka K l)
    (W : ValuationSubring (proL ka K l)) : ValuationSubring (proL ka K l) :=
  W.comap (σ.symm : proL ka K l →+* proL ka K l)

def GlGeoA : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    p.Prime → l.Prime → l ≠ p → CharP ka₁ p → CharP ka₂ p →
    B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    ∀ al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, proLPreservesInertia al → proLPreservesGenusTorsion p al →
    ∃ be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l,
      (∀ W, al '' inertiaSet (ConstantFieldCompositum₃ ka₂ K₂) (proL ka₂ K₂ l) W.1 =
        inertiaSet (ConstantFieldCompositum₃ ka₁ K₁) (proL ka₁ K₁ l) (be W).1) ∧
      ∀ (σ : proLGeometricGroup ka₂ K₂ l) (W : proLNontrivialPlace ka₂ K₂ l) (h₂ : glAct σ W.1 ≠ ⊤)
        (h₁ : glAct (al σ) (be W).1 ≠ ⊤), be ⟨glAct σ W.1, h₂⟩ = ⟨glAct (al σ) (be W).1, h₁⟩

def GlGeoB : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    p.Prime → l.Prime → l ≠ p → CharP ka₁ p → CharP ka₂ p →
    B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    ∀ al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, proLPreservesInertia al → proLPreservesGenusTorsion p al →
    ∀ be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l,
      ((∀ W, al '' inertiaSet (ConstantFieldCompositum₃ ka₂ K₂) (proL ka₂ K₂ l) W.1 =
        inertiaSet (ConstantFieldCompositum₃ ka₁ K₁) (proL ka₁ K₁ l) (be W).1) ∧
      ∀ (σ : proLGeometricGroup ka₂ K₂ l) (W : proLNontrivialPlace ka₂ K₂ l) (h₂ : glAct σ W.1 ≠ ⊤)
        (h₁ : glAct (al σ) (be W).1 ≠ ⊤), be ⟨glAct σ W.1, h₂⟩ = ⟨glAct (al σ) (be W).1, h₁⟩) →
    ∃ th : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l, ∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l),
      al g (th x) = th (g x)

theorem glGeo_of (hA : GlGeoA) (hB : GlGeoB) : geometricProLReconstruction := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ hp hl hlp h₁ h₂ hF₁ hF₂ al hi hr
  obtain ⟨be, hb⟩ := hA p l ka₁ ka₂ K₁ K₂ hp hl hlp h₁ h₂ hF₁ hF₂ al hi hr
  exact hB p l ka₁ ka₂ K₁ K₂ hp hl hlp h₁ h₂ hF₁ hF₂ al hi hr be hb

end G
end PadicSections

end
