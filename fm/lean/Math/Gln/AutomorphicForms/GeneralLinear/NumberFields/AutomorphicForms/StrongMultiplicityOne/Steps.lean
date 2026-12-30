import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Instances
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]
def cf (Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ) (w : AdelicBoundedContinuous k n) (g : G k n) : ℂ := Λ (RightTranslationOperator₂ g w)
def Reg (Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ) : Prop := ∀ w, Continuous (cf Λ w) ∧ ∀ β : G k n → ℂ, Continuous β → HasCompactSupport β → ∀ w' : AdelicBoundedContinuous k n,
  (∀ g, w' g = ∫ y, β y * w (g * y) ∂Measure.haar) → ∀ g, cf Λ w' g = ∫ y, β y * cf Λ w (g * y) ∂Measure.haar
def IsCarrierOfGoodSubmodule (V : Set (AdelicBoundedContinuous k n)) : Prop := ∃ P : Submodule ℂ (AdelicBoundedContinuous k n), Good P ∧ V = P
def CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n) := {w | IsCuspidalFunction₂ w ∧ IsPositiveScalarInvariant w}
def perp (A : Set (AdelicBoundedContinuous k n)) : Set (AdelicBoundedContinuous k n) := {w ∈ CentralInvariantCuspForms | ∀ a ∈ A, ∀ y, ip (RightTranslationOperator₂ y w) a = 0}
def fns (A : Set (AdelicBoundedContinuous k n)) : Set (G k n → ℂ) := (fun w : AdelicBoundedContinuous k n => ⇑w) '' A
variable (k n)
def St_inv : Prop := ∃ (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (c : ℝ), (∀ μ', IsInvariant μ' ↔ μ' = μ) ∧ 0 < c ∧ ∀ η (w w' : AdelicBoundedContinuous k n), IsChar η → IsInvariantRationalUnipotentFromRow n w → IsInvariantRationalUnipotentFromRow n w' →
  (∀ z g, w (blockScalarDiagonal n z * g) = η z * w g ∧ w' (blockScalarDiagonal n z * g) = η z * w' g) → ∫ y, w y.out⁻¹ * star (w' y.out⁻¹) ∂μ = c * ip w w'
def St_reg : Prop := (∀ (X : Type) [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] (D : X → ℂ) (u : X → G k n), Integrable D m → Measurable u →
    ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = ∫ x, D x * w (u x) ∂m) ∧
  (∀ (C : Set (G k n)) [CompactSpace C] (l : C(C, ℂ) →L[ℂ] ℂ), ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = l (w.toContinuousMap.restrict C)) ∧
  (∀ S : Set (AdelicBoundedContinuous k n →L[ℂ] ℂ), (∀ Λ ∈ S, Reg Λ) → IsCarrierOfGoodSubmodule {w | ∀ Λ ∈ S, cf Λ w = 0}) ∧ IsCarrierOfGoodSubmodule (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))
def St_perp : Prop := ∀ A : Set (AdelicBoundedContinuous k n), A ⊆ CentralInvariantCuspForms → IsCarrierOfGoodSubmodule (perp A) ∧ A ⊆ perp (perp A) ∧ A ∩ perp A ⊆ {0} ∧
  (IsCarrierOfGoodSubmodule A → ∀ w ∈ A, w ≠ 0 → ∃ e ∈ A, IsEigenform ⇑e ∧ (∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M ⇑e) ∧ ip w e ≠ 0)
def BipolarKernelExistence : Prop := ∀ V : Set (AdelicBoundedContinuous k n), V ⊆ CentralInvariantCuspForms → IsCarrierOfGoodSubmodule V →
  (∀ Λ, Reg Λ → (∃ w ∈ V, Λ w ≠ 0) → ∃ M α, KernelsHeckeCharacters.Ker M α ∧ ∃ p ∈ V, p ≠ 0 ∧ ∀ w ∈ V, ip w p = cv α (cv α (cf Λ w)) 1) ∧
  ∀ A ⊆ V, V ∩ perp A ⊆ {0} → ∀ w ∈ V, (∀ Λ, Reg Λ → (∀ a ∈ A, cf Λ a = 0) → Λ w = 0) ∧ OnCompacts (fns A) w ∧ ∀ ε > (0 : ℝ), ∃ u ∈ gen (fns A), n2 (u - ⇑w) < ε
def St_vecs : Prop := ∀ φ : AdelicBoundedContinuous k n, IsCuspForm ⇑φ → IsPositiveScalarInvariant φ → generatedCuspForms ⇑φ = fns (perp (perp {φ}) \ {0}) ∧ ∀ ψ ∈ generatedCuspForms ⇑φ, OnCompacts {⇑φ} ψ
def St_cls : Prop := ∀ f : AdelicBoundedContinuous k n, IsEigenform ⇑f → IsPositiveScalarInvariant f → let V := perp (perp {φ : AdelicBoundedContinuous k n | IsCuspForm ⇑φ ∧ IsPositiveScalarInvariant φ ∧ Agree ⇑f ⇑φ})
  ∀ w ∈ V, w ≠ 0 → perp (perp {w}) = V ∧ (IsEigenform ⇑w → Agree ⇑f ⇑w)
def St_main : Prop := (∀ (φ : G k n → ℂ) u, IsCuspForm φ → generatedCuspForms (tw u φ) = tw u '' generatedCuspForms φ) ∧ Strong k n
def HilbertSpaceRealization₂ : Prop := ∀ V : Submodule ℂ (AdelicBoundedContinuous k n), (V : Set (AdelicBoundedContinuous k n)) ⊆ CentralInvariantCuspForms → Good V →
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : V →ₗ[ℂ] H),
    DenseRange J ∧ (∀ η, Continuous fun g => U g η) ∧ (∀ w w' : V, ⟪J w', J w⟫_ℂ = ip w.1 w'.1 ∧ ∀ y, w'.1 = RightTranslationOperator₂ y w.1 → U y (J w) = J w') ∧
    ∀ D : H, ∃ Λ, Reg Λ ∧ ∀ w : V, Λ w.1 = ⟪D, J w⟫_ℂ
def St_irr : Prop := Hilbert k n
def St_sys : Prop := ∀ π : CuspRep k n, (∃ α, π.Has α) ∧ ∀ (π' : CuspRep k n) α α', π.Has α → π'.Has α' → (π = π' ↔ α =ᶠ[cofinite] α')
end GeneralLinearForms.MultOne
