import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.IntegralMatrix
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.InfiniteResidueField
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.IntegralPolynomialValues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

def oneAddGenericMatrix {Ω : Type} [Field Ω] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (N : Fin m → Matrix n n Ω) : Matrix n n (MvPolynomial (Fin m) Ω) :=
  1 + ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) Ω) • (N i).map (MvPolynomial.C : Ω →+* MvPolynomial (Fin m) Ω)

theorem isIntegral_one_add_sum_smul_of_commute {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {n : Type} [Fintype n] [DecidableEq n]
    {m : ℕ} (N : Fin m → Matrix n n Ω) (hc : ∀ i j, N i * N j = N j * N i)
    (hN : ∀ i, IsIntegral O (N i)) (x : Fin m → O) :
    IsIntegral O (1 + ∑ i, (x i : Ω) • N i) := by
  let S := Algebra.adjoin O (Set.range N)
  letI : CommRing S := Algebra.adjoinCommRingOfComm O (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -; exact hc i j)
  have hmem : ∀ i, N i ∈ S := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hS : ∀ i, IsIntegral O (⟨N i, hmem i⟩ : S) := fun i =>
    (isIntegral_algHom_iff S.val Subtype.val_injective).1 (hN i)
  have hz : IsIntegral O ((1 : S) + ∑ i, x i • (⟨N i, hmem i⟩ : S)) :=
    isIntegral_one.add (IsIntegral.sum _ fun i _ => (hS i).smul (x i))
  have := hz.map S.val
  convert this using 1
  rw [map_add, map_one, map_sum]
  congr 1

theorem eval_det_oneAddGenericMatrix {Ω : Type} [Field Ω] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (N : Fin m → Matrix n n Ω) (y : Fin m → Ω) :
    MvPolynomial.eval y (oneAddGenericMatrix N).det = (1 + ∑ i, y i • N i).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [oneAddGenericMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, Matrix.sum_apply]

theorem coeff_det_oneAddGenericMatrix_mem {Ω : Type} [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) {n : Type} [Fintype n]
    [DecidableEq n] {m : ℕ} (N : Fin m → Matrix n n Ω) (hc : ∀ i j, N i * N j = N j * N i)
    (hN : ∀ i, IsIntegral O (N i)) : ∀ a, ((oneAddGenericMatrix N).det).coeff a ∈ O := by
  have := infinite_residueField_of_isAlgClosed O
  refine mvPolynomial_coeff_mem_of_eval_mem O _ fun x => ?_
  rw [eval_det_oneAddGenericMatrix]
  exact det_mem_valuationSubring_of_isIntegral O _ (isIntegral_one_add_sum_smul_of_commute O N hc hN x)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
