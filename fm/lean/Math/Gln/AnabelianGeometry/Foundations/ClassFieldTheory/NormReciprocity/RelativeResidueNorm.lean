import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.ResidueBasis

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem NG_eq_aeval_det_relative_basis {ka F K k : Type} [Field ka] [Field F] [Field K] [Algebra ka F] [Algebra F K] [Algebra ka K]
    [IsScalarTower ka F K] [Field k] [IsAlgClosed k] [Algebra ka k]
    (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R] (γ : Fin T.m → R)
    (A : ValuationSubring F) (hA : ∀ c, algebraMap ka F c ∈ A)
    (hres : ∀ y ∈ A, ∃ c : ka, A.valuation (y - algebraMap ka F c) < 1) (x : B.HPlace ka K)
    (hx : x.1.comap (algebraMap F K) = A) [Finite (IsLocalRing.ResidueField x.1)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : @Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField x.1) _ _
      (residueFieldMapOver₂ A x.1 hx).toAlgebra.toModule) :
    T.NormOnePlusAtPlace γ x = MvPolynomial.aeval γ (oneAddGenericMatrix (fun i =>
      (@Algebra.leftMulMatrix (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField x.1) _ _
        (residueFieldMapOver₂ A x.1 hx).toAlgebra ι _ _ β (residueOrZero₂ x.1 (T.e i))).map
        ((algebraMap ka k).comp (baseResidueEquivConstants A hA hres : IsLocalRing.ResidueField A →+* ka)))).det := by
  obtain ⟨c, hc⟩ := baseResidue_basis A hA hres x hx β
  rw [NG_eq_aeval_det_residue T γ x c]
  congr 3
  funext i
  rw [hc, Matrix.map_map]
  rfl

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
