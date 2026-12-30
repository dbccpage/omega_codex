import Mathlib

noncomputable section

open scoped Topology

namespace PadicSections
namespace G
namespace ProSigmaTower

variable {L LN T T' : Type} [Field L] [Field LN] [Field T] [Field T'] [Algebra L T] [Algebra LN T']

theorem galConjMulEquiv_symm (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) (y : LN) :
    Th.symm (algebraMap LN T' y) = algebraMap L T (thL.symm y) := by
  apply Th.injective
  rw [RingEquiv.apply_symm_apply, hTh, RingEquiv.apply_symm_apply]

def galConjByRingEquiv (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) (σ : T ≃ₐ[L] T) : T' ≃ₐ[LN] T' :=
  AlgEquiv.ofRingEquiv (f := Th.symm.trans (σ.toRingEquiv.trans Th)) (fun y => by
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
    rw [galConjMulEquiv_symm thL Th hTh, AlgEquiv.commutes, hTh, RingEquiv.apply_symm_apply])

theorem galConjByRingEquiv_apply (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) (σ : T ≃ₐ[L] T) (x : T') :
    galConjByRingEquiv thL Th hTh σ x = Th (σ (Th.symm x)) := rfl

def galConjMulEquiv (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) : (T ≃ₐ[L] T) ≃* (T' ≃ₐ[LN] T') where
  toFun := galConjByRingEquiv thL Th hTh
  invFun := galConjByRingEquiv thL.symm Th.symm (galConjMulEquiv_symm thL Th hTh)
  left_inv σ := by
    ext x
    simp [galConjByRingEquiv_apply]
  right_inv τ := by
    ext x
    simp [galConjByRingEquiv_apply]
  map_mul' σ τ := by
    ext x
    simp [galConjByRingEquiv_apply, AlgEquiv.mul_apply]

theorem galConjMulEquiv_apply (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) (σ : T ≃ₐ[L] T) (x : T') :
    galConjMulEquiv thL Th hTh σ x = Th (σ (Th.symm x)) := rfl

end ProSigmaTower
end G
end PadicSections
