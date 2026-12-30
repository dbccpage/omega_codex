module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.ValuesIndependent

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace AbelianVariety

variable {F : Type} [Field F]

@[instance_reducible] def sectionsAlgebra (A : AbelianVariety F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end AbelianVariety

def ComplexSectionsIsDomain : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sectionsAlgebra W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def FunctionFieldTrdegLeDim : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F), Algebra.trdeg F A.functionField ≤ A.dim

def ComplexSectionsTrdegLe : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sectionsAlgebra W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def SectionValuesJacobian : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.IsExponential t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.levelMap u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          AbelianVariety.sectionValue (Additive.toMul (A.levelMap u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def ComplexSectionsTrdegLeOf : Prop :=
  ComplexSectionsIsDomain → FunctionFieldTrdegLeDim → ComplexSectionsTrdegLe

def AffineValuesIndependentOf : Prop :=
  ComplexSectionsIsDomain → ComplexSectionsTrdegLe → SectionValuesJacobian → AffineValuesIndependent

end AbcNumberFields.ThetaHeights
