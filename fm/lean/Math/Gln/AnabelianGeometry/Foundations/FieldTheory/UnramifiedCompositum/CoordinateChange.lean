import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UnramifiedCompositum.RootMembership

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace TameExtensionTransfer

open IntermediateFieldPreimage TameExtensionGenerators TameExtensionGeneratorMap TameExtensionRoots

variable {F F' : Type} [Field F] [Field F']

theorem mem_comap_equiv {L L' : Type*} [Field L] [Field L'] (ψ : L ≃+* L')
    (w : ValuationSubring L') (x : L) : x ∈ w.comap ψ.toRingHom ↔ ψ x ∈ w := Iff.rfl

theorem offFour_iff (c : F) (w : ValuationSubring (HE.Cl (RatFunc F))) : HE.OffFour c w ↔
    ((HE.ratFuncVariableInClosure (F := F)) ≠ 0 ∧ (HE.ratFuncVariableInClosure (F := F))⁻¹ ∈ w) ∧ ((HE.ratFuncVariableInClosure (F := F)) - 1 ≠ 0 ∧ (HE.ratFuncVariableInClosure (F := F) - 1)⁻¹ ∈ w) ∧
    ((HE.ratFuncVariableInClosure (F := F)) - algebraMap F _ c ≠ 0 ∧ (HE.ratFuncVariableInClosure - algebraMap F (HE.Cl (RatFunc F)) c)⁻¹ ∈ w) ∧
    (HE.ratFuncVariableInClosure (F := F)) ∈ w := by
  simp only [HE.OffFour, val_lt_one_iff, val_one_lt_iff, not_or, not_not]

theorem forall_not_valuation_lt_one_iff (T : Finset (HE.Cl (RatFunc F))) (w : ValuationSubring (HE.Cl (RatFunc F))) :
    (∀ t ∈ (T : Set (HE.Cl (RatFunc F))), ¬ w.valuation t < 1) ↔ ∀ t ∈ T, t ≠ 0 ∧ t⁻¹ ∈ w := by
  simp only [Finset.mem_coe, val_lt_one_iff, not_or, not_not]

theorem const_mem (p : ℕ) (c : F) : algebraMap F (HE.Cl (RatFunc F)) c ∈ HE.kz (F := F) p := by
  rw [IsScalarTower.algebraMap_apply F (RatFunc F)]; exact IntermediateField.algebraMap_mem _ _

theorem zz_ne_constant (c : F) : (HE.ratFuncVariableInClosure (F := F)) ≠ algebraMap F (HE.Cl (RatFunc F)) c := by
  intro h
  rw [IsScalarTower.algebraMap_apply F (RatFunc F), HE.ratFuncVariableInClosure] at h
  have h2 := (algebraMap (RatFunc F) (HE.Cl (RatFunc F))).injective h
  have := congrArg RatFunc.intDegree h2
  simp at this

theorem kz_transfer_ringEquiv (p : ℕ) (ψ : HE.Cl (RatFunc F) ≃+* HE.Cl (RatFunc F'))
    (h : ∀ r : RatFunc F, ψ (algebraMap (RatFunc F) _ r) ∈ HE.kz (F := F') p) :
    ∀ x ∈ HE.kz (F := F) p, ψ x ∈ HE.kz (F := F') p := by
  have : HE.kz (F := F) p ≤ pull ψ.toRingHom (HE.kz (F := F') p) h :=
    IntermediateField.adjoin_le_iff.2 fun x hx =>
      IntermediateField.subset_adjoin _ _ ((kSet_map p ψ x).2 hx)
  exact fun x hx => this hx

end TameExtensionTransfer
end G
end PadicSections
