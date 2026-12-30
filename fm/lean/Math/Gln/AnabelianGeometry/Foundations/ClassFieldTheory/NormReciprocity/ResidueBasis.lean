import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.ResidueDeterminant
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.ConstantResidueField

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka F K : Type} [Field ka] [Field F] [Field K] [Algebra ka F] [Algebra F K] [Algebra ka K]
  [IsScalarTower ka F K]

def constantsToBaseRing (A : ValuationSubring F) (hA : ∀ c, algebraMap ka F c ∈ A) : ka →+* A :=
  (algebraMap ka F).codRestrict A.toSubring hA

def baseResidueEquivConstants (A : ValuationSubring F) (hA : ∀ c, algebraMap ka F c ∈ A)
    (hres : ∀ y ∈ A, ∃ c : ka, A.valuation (y - algebraMap ka F c) < 1) :
    IsLocalRing.ResidueField A ≃+* ka :=
  (RingEquiv.ofBijective ((IsLocalRing.residue A).comp (constantsToBaseRing A hA))
    (residue_comp_bijective_of_valuation_sub_lt_one A (constantsToBaseRing A hA) hres)).symm

theorem baseResidueEquivConstants_j (A : ValuationSubring F) (hA : ∀ c, algebraMap ka F c ∈ A)
    (hres : ∀ y ∈ A, ∃ c : ka, A.valuation (y - algebraMap ka F c) < 1) (c : ka) :
    baseResidueEquivConstants A hA hres (IsLocalRing.residue A (constantsToBaseRing A hA c)) = c :=
  (RingEquiv.ofBijective ((IsLocalRing.residue A).comp (constantsToBaseRing A hA))
    (residue_comp_bijective_of_valuation_sub_lt_one A (constantsToBaseRing A hA) hres)).symm_apply_apply c

theorem constantsToBaseRing_eq (A : ValuationSubring F) (hA : ∀ c, algebraMap ka F c ∈ A)
    (hres : ∀ y ∈ A, ∃ c : ka, A.valuation (y - algebraMap ka F c) < 1) (r : IsLocalRing.ResidueField A) :
    IsLocalRing.residue A (constantsToBaseRing A hA (baseResidueEquivConstants A hA hres r)) = r :=
  (RingEquiv.ofBijective ((IsLocalRing.residue A).comp (constantsToBaseRing A hA))
    (residue_comp_bijective_of_valuation_sub_lt_one A (constantsToBaseRing A hA) hres)).apply_symm_apply r

theorem residueFieldMap_residue_constants (A : ValuationSubring F) (hA : ∀ c, algebraMap ka F c ∈ A) (x : B.HPlace ka K)
    (hx : x.1.comap (algebraMap F K) = A) (c : ka) :
    residueFieldMapOver₂ A x.1 hx (IsLocalRing.residue A (constantsToBaseRing A hA c)) =
      IsLocalRing.residue x.1 (constantsToPlaceRing x c) := by
  unfold residueFieldMapOver₂
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1
  apply Subtype.ext
  show algebraMap F K (algebraMap ka F c) = algebraMap ka K c
  rw [← IsScalarTower.algebraMap_apply]

theorem baseResidue_basis (A : ValuationSubring F) (hA : ∀ c, algebraMap ka F c ∈ A)
    (hres : ∀ y ∈ A, ∃ c : ka, A.valuation (y - algebraMap ka F c) < 1) (x : B.HPlace ka K)
    (hx : x.1.comap (algebraMap F K) = A) {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : @Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField x.1) _ _
      (residueFieldMapOver₂ A x.1 hx).toAlgebra.toModule) :
    ∃ c : @Module.Basis ι ka (IsLocalRing.ResidueField x.1) _ _ (residueFieldAlgebraOfConstants (constantsToPlaceRing x)).toModule,
      ∀ y : IsLocalRing.ResidueField x.1,
        @Algebra.leftMulMatrix ka (IsLocalRing.ResidueField x.1) _ _ (residueFieldAlgebraOfConstants (constantsToPlaceRing x)) ι _ _ c y =
          (@Algebra.leftMulMatrix (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField x.1) _ _
            (residueFieldMapOver₂ A x.1 hx).toAlgebra ι _ _ β y).map (baseResidueEquivConstants A hA hres) := by
  letI iA := (residueFieldMapOver₂ A x.1 hx).toAlgebra
  letI ik := residueFieldAlgebraOfConstants (constantsToPlaceRing x)
  have h : ∀ (r : IsLocalRing.ResidueField A) (y : IsLocalRing.ResidueField x.1),
      (baseResidueEquivConstants A hA hres r) • y = r • y := by
    intro r y
    rw [Algebra.smul_def, Algebra.smul_def]
    congr 1
    conv_rhs => rw [← constantsToBaseRing_eq A hA hres r]
    show IsLocalRing.residue x.1 (constantsToPlaceRing x _) = residueFieldMapOver₂ A x.1 hx _
    rw [residueFieldMap_residue_constants A hA x hx]
  refine ⟨β.mapCoeffs (baseResidueEquivConstants A hA hres) h, fun y => ?_⟩
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.mapCoeffs_apply]
  simp [Module.Basis.mapCoeffs]

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
