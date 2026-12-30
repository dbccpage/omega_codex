import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.ConstantModelReduction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def Fix : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    ∀ f : C.F, (∀ σ : Ω ≃ₐ[k] Ω, (C.lift σ).σ f = f) → f ∈ C.FunctionSubfieldOver (k0 k k Ω)

def PartA : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ L : Subfield k, SL p L → ¬ MoC C → ∃ F₁ : Subfield C.F, IsFormOver₂ C L F₁ ∧
    ∀ (Δ : CoordinateDerivation₂ C) (D : Ω → Ω), DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D 0

def PartB : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ (C₁ : Cv k Ω) (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), C₁.IsCurveModel → IsFrobeniusTwistMap k p i C C₁ j → (MoC C ↔ MoC C₁)

theorem cst_of_parts (hA : PartA) (hB : PartB) : Cst := by
  intro p k Ω _ _ _ hp hU C hC
  exact ⟨fun L hL hM => hA p k Ω hp hU C hC L hL hM,
    fun C₁ i j hC₁ hT => hB p k Ω hp hU C hC C₁ i j hC₁ hT⟩

end PadicSections.G.ConstantModelReduction
