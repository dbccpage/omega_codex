import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Data.Complex.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion

theorem expand {I W : Type} [Fintype I] [LinearOrder I] [AddCommGroup W] [Module ℂ W] {k : ℕ}
    (ω : (I → ℂ) [⋀^Fin k]→ₗ[ℂ] W) (c : Fin k → I → ℂ) :
    ω c = ∑ s : {P : Finset I // P.card = k},
      (Matrix.of fun a m : Fin k => c m (s.1.orderEmbOfFin s.2 a)).det •
        ω (fun m => Pi.single (s.1.orderEmbOfFin s.2 m) 1) := by
  let b := Pi.basisFun ℂ I
  have h1 : ω c = exteriorPower.alternatingMapLinearEquiv ω (exteriorPower.ιMulti ℂ k c) :=
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti ω c).symm
  rw [h1, ← (b.exteriorPower k).sum_repr (exteriorPower.ιMulti ℂ k c), map_sum]
  refine Finset.sum_equiv (Equiv.subtypeEquivRight (fun _ => Iff.rfl)) (by simp) (fun s _ => ?_)
  rw [map_smul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  congr 1
  · rw [← Matrix.det_transpose]
    congr 1
  · congr 1
    funext m
    simp [b, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rfl

end ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion
