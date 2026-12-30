import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticeBasis
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.StableLatticeStatement

noncomputable section

namespace PadicSections
namespace G

open Matrix

attribute [local instance] PadicIntAlgebra

theorem exists_stable_lattice_integralClosure : StableLatticeExists₂ := by
  intro l _ E _ _ _ S n u hsp hS
  have := isScalarTower_padicInt_padic l E
  set O := integralClosure ℤ_[l] E
  obtain ⟨B, hB⟩ := exists_basis_span_integralClosure_eq l E n u hsp
  set P : Matrix (Fin 2) (Fin 2) E := (Pi.basisFun E (Fin 2)).toMatrix B with hP
  let hPi : Invertible P := (Pi.basisFun E (Fin 2)).invertibleToMatrix B
  refine ⟨unitOfInvertible P, ?_⟩
  intro A hA
  have hst : ∀ x ∈ Submodule.span O (Set.range u),
      A *ᵥ x ∈ Submodule.span O (Set.range u) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hS A hA k
      rw [hc]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      have e : ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom (c j)) • u j =
          (algebraMap ℤ_[l] O (c j)) • u j := rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have e : A *ᵥ (a • x) = a • (A *ᵥ x) := Matrix.mulVec_smul A (a : E) x
      rw [e]; exact Submodule.smul_mem _ _ hx
  set C : Matrix (Fin 2) (Fin 2) E := fun i j => B.repr (A *ᵥ B j) i with hC
  have hCO : ∀ i j, C i j ∈ O := by
    intro i j
    have hmem : A *ᵥ B j ∈ Submodule.span O (Set.range B) := by
      rw [hB]; apply hst; rw [← hB]; exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hmem
    have e : A *ᵥ B j = ∑ i, (c i : E) • B i := hc.symm
    have : C i j = (c i : E) := by
      simp only [hC, e, B.repr_sum_self]
    rw [this]; exact (c i).2
  have hAP : A * P = P * C := by
    ext r j
    have key := congrFun (B.sum_repr (A *ᵥ B j)) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at key
    have l1 : (A * P) r j = (A *ᵥ B j) r := by
      simp only [Matrix.mul_apply, hP, Module.Basis.toMatrix_apply, Pi.basisFun_repr]; rfl
    have r1 : (P * C) r j = ∑ i, B.repr (A *ᵥ B j) i * B i r := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hP, Module.Basis.toMatrix_apply, Pi.basisFun_repr, mul_comm]
    rw [l1, r1, key]
  have hfin : ((unitOfInvertible P)⁻¹ : GeneralLinearGroup (Fin 2) E) * A *
      ((unitOfInvertible P : GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = C := by
    rw [val_inv_unitOfInvertible, val_unitOfInvertible, Matrix.mul_assoc, hAP,
      invOf_mul_cancel_left]
  intro i j
  rw [hfin]
  obtain ⟨f, hf, hev⟩ := hCO i j
  exact ⟨f, hf, by rw [Polynomial.eval_map]; exact hev⟩

end G
end PadicSections
