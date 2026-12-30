import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.DualIdealMembership
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Vanishing

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace LatticeFormProjection

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {m : Type} [Fintype m] [DecidableEq m]

theorem latticeFormVector_add (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (f g : Module.Dual O (m → O)) :
    LatticeFormVector j P (f + g) = LatticeFormVector j P f + LatticeFormVector j P g := by
  unfold LatticeFormVector
  rw [← Matrix.mulVec_add]
  congr 1
  funext i
  simp

theorem latticeFormVector_zero (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) :
    LatticeFormVector j P (0 : Module.Dual O (m → O)) = 0 := by
  unfold LatticeFormVector
  have : (fun i : m => j ((0 : Module.Dual O (m → O)) (Pi.single i 1))) = 0 := by funext i; simp
  rw [this, Matrix.mulVec_zero]

theorem latticeFormVector_proj (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (k : m) :
    LatticeFormVector j P (LinearMap.proj k : (m → O) →ₗ[O] O) = fun i => P.val i k := by
  unfold LatticeFormVector
  have : (fun i : m => j ((LinearMap.proj k : (m → O) →ₗ[O] O) (Pi.single i 1))) = Pi.single k 1 := by
    funext i
    by_cases h : i = k
    · subst h; simp
    · simp [Pi.single_apply, h, Ne.symm h]
  rw [this]
  funext i
  simp [Matrix.mulVec_single]

theorem latticeFormVector_norm (j : O →+* EllAdicAlgClosure l) (hj : ∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c)
    (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (c : ℕ) (f : Module.Dual O (m → O))
    (hf : f ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Module.Dual O (m → O)))) :
    ‖LatticeFormVector j P f‖ ≤ (∑ i, ∑ k, ‖P.val i k‖) * ‖(l : EllAdicAlgClosure l)‖ ^ c := by
  unfold LatticeFormVector
  refine (LatticeNormIdeal.mulVec_norm _ _).trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg _) _)).mpr fun i => ?_
  exact (hj _ c).mp ((LatticeNormIdeal.mem_J_iff c f).mp hf i)

end LatticeFormProjection
end AffineCurveCorrespondences
end G
end PadicSections
