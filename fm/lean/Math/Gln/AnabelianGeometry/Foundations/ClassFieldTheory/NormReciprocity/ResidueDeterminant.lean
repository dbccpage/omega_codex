import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.EmbeddingProduct
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.Part16

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem NG_eq_aeval_det_residue {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k] [Algebra ka k]
    (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R] (γ : Fin T.m → R) (x : B.HPlace ka K)
    [Finite (IsLocalRing.ResidueField x.1)] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : @Module.Basis ι ka (IsLocalRing.ResidueField x.1) _ _ (residueFieldAlgebraOfConstants (constantsToPlaceRing x)).toModule) :
    T.NormOnePlusAtPlace γ x = MvPolynomial.aeval γ (@oneAddGenericMatrix k _ ι _ _ T.m (fun i =>
      (@Algebra.leftMulMatrix ka (IsLocalRing.ResidueField x.1) _ _ (residueFieldAlgebraOfConstants (constantsToPlaceRing x)) ι _ _ c
        (residueOrZero₂ x.1 (T.e i))).map (algebraMap ka k))).det := by
  letI := residueFieldAlgebraOfConstants (constantsToPlaceRing x)
  have : Fintype (IsLocalRing.ResidueField x.1) := Fintype.ofFinite _
  have : FiniteDimensional ka (IsLocalRing.ResidueField x.1) := Module.Finite.of_basis c
  rw [NG_eq_prod_embeddings, det_oneAddGenericMatrix_eq_prod_algHom c (by rw [AlgHom.card, Module.finrank_eq_card_basis c]), map_prod,
    finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun τ _ => ?_
  simp [Algebra.smul_def, mul_comm]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
