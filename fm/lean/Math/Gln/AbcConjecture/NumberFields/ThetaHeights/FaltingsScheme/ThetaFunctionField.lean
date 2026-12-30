module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.Statements
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.Statements
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def thetaFunctionRatio {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M)
    (z : Fin g → ℂ) : ℂ :=
  thetaFunction M τ z c / thetaFunction M τ z (zeroCharacteristic hM)

namespace AbelianVariety

variable {F : Type} [Field F]

def IsPrincipalTorusBy (A : AbelianVariety F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  IsExponential t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def levelMap (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.points σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.points σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def HasValuesOn (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.points σ)
    (f : A.functionField) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = sectionValue (Additive.toMul (ψ z)).left U s

end AbelianVariety

def RationalFunctionValues : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.IsExponential t u →
    N.det ≠ 0 →
    (∀ (f : A.functionField) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.HasValuesOn (A.levelMap u N M) f h V) ∧
    (∀ (f f' : A.functionField) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.HasValuesOn (A.levelMap u N M) f h V → A.HasValuesOn (A.levelMap u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.HasValuesOn (A.levelMap u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def ThetaRatioRational : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω → A.IsPrincipalTorusBy t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : Characteristic A.dim M → L), i.comp (algebraMap K L) = σ →
      ProportionalTo i (thetaConstant M Ω) y → A.TorsionRationalOver (4 * M ^ 2) j →
    ∀ c : Characteristic A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.HasValuesOn (A.levelMap u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, thetaFunctionRatio hM Ω c z = ∑ k, i (a k) * h k z

def ThetaRatiosGenerateComplex : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.points σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω →
      A.IsPrincipalTorusBy t u N Ω →
    ∀ (f : A.functionField) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (Characteristic A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.HasValuesOn (A.levelMap u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => thetaFunction M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => thetaFunction M Ω z c) P / eval (fun c => thetaFunction M Ω z c) Q

def ThetaFunctionFieldOfTorsionOf : Prop :=
  ThetaLineDifferentiable → ThetaRelationsIsPrime → ThetaNullNotRelation → RationalFunctionValues →
    ThetaRatioRational → ThetaRatiosGenerateComplex → FunctionFieldConstants →
    ThetaFunctionFieldOfTorsion

def ThetaRelationsDefinedOverOfTorsion : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω → A.IsPrincipalTorusBy t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : Characteristic A.dim M → L), i.comp (algebraMap K L) = σ →
      ProportionalTo i (thetaConstant M Ω) y → A.TorsionRationalOver (4 * M ^ 2) j →
      ThetaRelationsDefinedOver L i Ω M

def ThetaRelationsDefinedOverOf : Prop :=
  ThetaLineDifferentiable → ThetaRelationsHomogeneous → RationalFunctionValues → ThetaRatioRational →
    FunctionFieldConstants → ThetaRelationsDefinedOverOfTorsion

end AbcNumberFields.ThetaHeights
