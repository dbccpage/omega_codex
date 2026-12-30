import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.EqualIntermediateFields

noncomputable section

namespace PadicSections
namespace G
namespace EqualFieldGaloisCast

open EqualIntermediateFieldCast

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def ta {T1 T2 : IntermediateField L A} (h : T1 = T2) : T1 ≃ₐ[L] T2 :=
  { tc h with commutes' := fun _ => rfl }

@[simp] theorem coe_fieldAlgCast {T1 T2 : IntermediateField L A} (h : T1 = T2) (x : T1) : ((ta h x : T2) : A) = x := rfl

def dm {T1 T2 : IntermediateField L A} (h : T1 = T2) : (T1 ≃ₐ[L] T1) ≃* (T2 ≃ₐ[L] T2) :=
  AlgEquiv.autCongr (ta h)

theorem galoisMulCast_apply_fieldCast {T1 T2 : IntermediateField L A} (h : T1 = T2) (τ : T1 ≃ₐ[L] T1) (x : T1) :
    dm h τ (tc h x) = tc h (τ x) := rfl

theorem dm_apply_eq_conj {T1 T2 : IntermediateField L A} (h : T1 = T2) (τ : T1 ≃ₐ[L] T1) (y : T2) :
    dm h τ y = tc h (τ ((tc h).symm y)) := rfl

theorem dm_symm_apply_eq_conj {T1 T2 : IntermediateField L A} (h : T1 = T2) (τ : T2 ≃ₐ[L] T2) (x : T1) :
    (dm h).symm τ x = (tc h).symm (τ (tc h x)) := rfl

theorem continuous_dm {T1 T2 : IntermediateField L A} (h : T1 = T2) : Continuous (dm h) := by
  subst h
  have e : ⇑(dm (rfl : T1 = T1)) = id := funext fun τ => AlgEquiv.ext fun x => rfl
  rw [e]; exact continuous_id

theorem continuous_dm_symm {T1 T2 : IntermediateField L A} (h : T1 = T2) : Continuous (dm h).symm := by
  subst h
  have e : ⇑(dm (rfl : T1 = T1)).symm = id := funext fun τ => AlgEquiv.ext fun x => rfl
  rw [e]; exact continuous_id

def dc {T1 T2 : IntermediateField L A} (h : T1 = T2) : (T1 ≃ₐ[L] T1) ≃ₜ* (T2 ≃ₐ[L] T2) :=
  { dm h with continuous_toFun := continuous_dm h, continuous_invFun := continuous_dm_symm h }

theorem galoisCast_apply_fieldCast₂ {T1 T2 : IntermediateField L A} (h : T1 = T2) (τ : T1 ≃ₐ[L] T1) (x : T1) :
    dc h τ (tc h x) = tc h (τ x) := rfl

theorem galoisCast_apply_eq_conj₂ {T1 T2 : IntermediateField L A} (h : T1 = T2) (τ : T1 ≃ₐ[L] T1) (y : T2) :
    dc h τ y = tc h (τ ((tc h).symm y)) := rfl

theorem galoisCast_symm_apply₂ {T1 T2 : IntermediateField L A} (h : T1 = T2) (τ : T2 ≃ₐ[L] T2) (x : T1) :
    (dc h).symm τ x = (tc h).symm (τ (tc h x)) := rfl

end EqualFieldGaloisCast
end G
end PadicSections
