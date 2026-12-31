import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def gen (A : Set (G k n → ℂ)) : Submodule ℂ (G k n → ℂ) := Submodule.span ℂ {w | ∃ φ ∈ A, ∃ y, w = fun g => φ (g * y)}
def IsInvariant (μ : Measure (G k n ⧸ RationalTimesCentre k n)) : Prop := IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G k n) _ μ
def generatedCuspForms (φ : G k n → ℂ) : Set (G k n → ℂ) := {ψ | IsCuspForm ψ ∧
  (∀ z (c : ℂ), (∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) → ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) ∧
  ∀ μ : Measure (G k n ⧸ RationalTimesCentre k n), IsInvariant μ → ∀ ε > (0 : ℝ), ∃ w ∈ gen {φ}, ∫ y, ‖w y.out⁻¹ - ψ y.out⁻¹‖ ^ 2 ∂μ < ε}
def Irr (φ : G k n → ℂ) : Prop := IsCuspForm φ ∧ ∀ ψ ∈ generatedCuspForms φ, generatedCuspForms ψ = generatedCuspForms φ
variable (k n) in
def CuspRep : Type := {π : Set (G k n → ℂ) // ∃ φ, Irr φ ∧ π = generatedCuspForms φ}
def CuspRep.Has (π : CuspRep k n) (α : Pl k → Multiset ℂ) : Prop := ∃ φ ∈ π.1, ∀ᶠ v in cofinite, Sat v φ (α v)
def Agree (φ ψ : G k n → ℂ) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v φ a ∧ Sat v ψ a
def IsEigenform (φ : G k n → ℂ) : Prop := IsCuspForm φ ∧ ∀ᶠ v in cofinite, ∃ a, Sat v φ a
def OnCompacts (A : Set (G k n → ℂ)) (ψ : G k n → ℂ) : Prop := ∀ C, IsCompact C → ∀ ε > (0 : ℝ), ∃ w ∈ gen A, ∀ g ∈ C, ‖w g - ψ g‖ < ε
def IsSameIsobaricSum (Y Y' : RealIsobaricSum k) : Prop := ∃ e : Fin Y.r ≃ Fin Y'.r, ∀ i, Y'.x (e i) = Y.x i ∧
  (⟨_, generatedCuspForms (Y.f i).φ⟩ : Σ m, Set (G k m → ℂ)) = ⟨_, generatedCuspForms (Y'.f (e i)).φ⟩

section
variable (k n)
def Strong : Prop := ∀ φ : G k n → ℂ, IsCuspForm φ → φ ∈ generatedCuspForms φ ∧ (∃ e ∈ generatedCuspForms φ, IsEigenform e) ∧ (∀ ψ ∈ generatedCuspForms φ, OnCompacts {φ} ψ) ∧
  (IsEigenform φ → Irr φ ∧ ∀ ψ, IsEigenform ψ → (Agree φ ψ ↔ generatedCuspForms φ = generatedCuspForms ψ))
def Hilbert : Prop := ∀ (φ : G k n → ℂ) (μ : Measure (G k n ⧸ RationalTimesCentre k n)), Irr φ → IsInvariant μ →
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : G k n →* H ≃ₗᵢ[ℂ] H) (ξ : H),
    (∀ η, Continuous fun g => U g η) ∧ (∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g, ∀ η ∈ W, U g η ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ g, ⟪ξ, U g ξ⟫_ℂ = ∫ y, φ (y.out⁻¹ * g) * star (φ y.out⁻¹) ∂μ
end
def End : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), 0 < n →
  (∃! μ : Measure (G k n ⧸ RationalTimesCentre k n), IsInvariant μ) ∧ Strong k n ∧ Hilbert k n

end GeneralLinearForms.MultOne
