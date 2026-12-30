import Gln.Functoriality.Statements.CentreFiniteness.Statement
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
variable {T : Type}
def Split {A : Type} [CommRing A] [Algebra ℝ A] (χ : T → A →ₐ[ℝ] ℂ) : Prop :=
  Submodule.span ℂ (Set.range fun (x : A) (τ : T) => χ τ x) = ⊤ ∧ ∀ x, (∀ τ, χ τ x ≠ 0) → IsUnit x
section an
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
variable {F n} in
theorem smoothAtInfinity_mul {φ ψ : AdelicFunction F n} (a : IsSmoothAtInfinity φ) (b : IsSmoothAtInfinity ψ) : IsSmoothAtInfinity (φ * ψ) := by
  intro g
  obtain ⟨Φ, p, q⟩ := a g
  obtain ⟨Ψ, r, s⟩ := b g
  exact ⟨fun x => Φ x * Ψ x, ContDiffOn.mul p r, fun h => by simp only [Pi.mul_apply, q, s]⟩
variable {F n} in
theorem smoothAtInfinity_add {φ ψ : AdelicFunction F n} (a : IsSmoothAtInfinity φ) (b : IsSmoothAtInfinity ψ) : IsSmoothAtInfinity (φ + ψ) := by
  intro g
  obtain ⟨Φ, p, q⟩ := a g
  obtain ⟨Ψ, r, s⟩ := b g
  exact ⟨fun x => Φ x + Ψ x, ContDiffOn.add p r, fun h => by simp only [Pi.add_apply, q, s]⟩
def SmoothFunctionAlgebra₂ : Subalgebra ℂ (AdelicFunction F n) where
  carrier := {φ | IsSmoothAtInfinity φ}
  mul_mem' := smoothAtInfinity_mul
  add_mem' := smoothAtInfinity_add
  algebraMap_mem' c := show IsSmoothAtInfinity (fun _ => c) from fun g => ⟨fun _ => c, contDiffOn_const, fun h => by simp only []⟩
abbrev InfiniteAdeleMatrix := Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)
abbrev SmoothFunctionEnd₂ := Module.End ℂ (SmoothFunctionAlgebra₂ F n)
end an
def AllF (P : ∀ (F : Type) [Field F] [NumberField F], ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), P F n
def LieDerivInCoordinates : Prop := AllF fun F _ _ n => IsOpen {x : Fin n → Fin n → InfiniteAdeleSpace F | IsUnit (Matrix.of x).det} ∧
  ∀ (f : AdelicFunction F n) (g : RamanujanSelberg.G F n) (Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ), ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det} →
    (∀ h : GL (Fin n) (InfiniteAdeleSpace F), f (g * jArch h) = Φ h.val) → ∀ (Y : InfiniteAdeleMatrix F n) (h : GL (Fin n) (InfiniteAdeleSpace F)), D Y f (g * jArch h) = fderiv ℝ Φ h.val fun a b => (h.val * Y) a b
def LieActionEndomorphismExistence : Prop := AllF fun F _ _ n => ∃ (L : InfiniteAdeleMatrix F n →ₗ[ℝ] SmoothFunctionEnd₂ F n) (ρ : GL (Fin n) (InfiniteAdeleSpace F) →* SmoothFunctionEnd₂ F n),
  (∀ Y f, (L Y f).1 = D Y f.1) ∧ (∀ h f, (ρ h f).1 = rt (jArch h) f.1) ∧ (∀ Y f g, L Y (f * g) = f * L Y g + L Y f * g) ∧
  (∀ h Y, ρ h * L Y = L (h.val * Y * h⁻¹.val) * ρ h) ∧
  ∀ (l : InfiniteAdeleSpace F →ₗ[ℝ] ℂ) a b, ∃ f : SmoothFunctionAlgebra₂ F n, f.1 1 = 0 ∧ ∀ Y, (L Y f).1 1 = l (Y a b)
def LieActionOfCoordinates : Prop := LieDerivInCoordinates → LieActionEndomorphismExistence
def LieDerivCommutatorFormula : Prop := AllF fun F _ _ n => ∀ (f : AdelicFunction F n) (Y Y' : InfiniteAdeleMatrix F n), IsSmoothAtInfinity f →
  D Y (D Y' f) - D Y' (D Y f) = D (Y * Y' - Y' * Y) f
def CommutatorFormulaOfCoordinates : Prop := LieDerivInCoordinates → LieDerivCommutatorFormula
def ZPc : Prop := AllF fun F _ _ n => ∀ L : InfiniteAdeleMatrix F n →ₗ[ℝ] SmoothFunctionEnd₂ F n, (∀ Y f, (L Y f).1 = D Y f.1) →
  ∃ (T : Type) (_ : Fintype T) (χ : T → InfiniteAdeleSpace F →ₐ[ℝ] ℂ) (E : T → Fin n → Fin n → SmoothFunctionEnd₂ F n), Split χ ∧
    (∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) ∧
    (AtInf fun _ _ j => ∃ τ, ∀ a b f, (E τ a b f).1 = RamanujanSelberg.elementaryLieDerivative j a b f.1) ∧
    ∀ τ P, AtInf (F := F) (n := n) P → ∃ (𝕜 : Type) (_ : RCLike 𝕜) (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n), P 𝕜 j ∧
      ∀ a b f, (E τ a b f).1 = RamanujanSelberg.elementaryLieDerivative j a b f.1
def PlaceCentreFiniteness : Prop := LieDerivInCoordinates → ZPc
end AutomorphicRepComparison.Z
