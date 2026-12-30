import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.CommutingMatrices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.NormResidueDefs

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

theorem residue_det_oneAddGenericMatrix_coeff {F : Type} [Field F] (A : ValuationSubring F) {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (M : Fin m → Matrix ι ι F) (hM : ∀ i p q, M i p q ∈ A) (α : Fin m →₀ ℕ) :
    ∃ h : (oneAddGenericMatrix M).det.coeff α ∈ A, IsLocalRing.residue A ⟨_, h⟩ =
      (oneAddGenericMatrix (fun i => (M i).map (residueOrZero₂ A))).det.coeff α := by
  let MA : Fin m → Matrix ι ι A := fun i => Matrix.of fun p q => ⟨M i p q, hM i p q⟩
  let NA : Matrix ι ι (MvPolynomial (Fin m) A) :=
    1 + ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) A) • (MA i).map MvPolynomial.C
  have h1 : oneAddGenericMatrix M = (MvPolynomial.map (algebraMap A F)).mapMatrix NA := by
    ext p q
    simp [oneAddGenericMatrix, NA, MA, Matrix.one_apply, Matrix.sum_apply]
  have h2 : oneAddGenericMatrix (fun i => (M i).map (residueOrZero₂ A)) =
      (MvPolynomial.map (IsLocalRing.residue A)).mapMatrix NA := by
    ext p q
    simp [oneAddGenericMatrix, NA, MA, Matrix.one_apply, Matrix.sum_apply, residueOrZero₂, hM]
  rw [h1, ← RingHom.map_det, CompatibilityTheory.MvPolynomial.coeff_map]
  refine ⟨(NA.det.coeff α).2, ?_⟩
  rw [h2, ← RingHom.map_det, CompatibilityTheory.MvPolynomial.coeff_map]
  rfl

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
