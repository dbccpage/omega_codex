import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.HurwitzStep
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenusTransport

noncomputable section

namespace PadicSections
namespace G

open B

theorem fixedFieldGenusTransfer_holds : FixedFieldGenusTransfer := by
  intro k L A _ _ _ _ _ l S H _ x m γ
  classical
  set M := twT k L A l S
  set N := IntermediateField.fixedField H
  set σ := x.restrictNormal N
  set F1 := IntermediateField.fixedField (Subgroup.closure {x ^ m} ⊔ H)
  set F2 := IntermediateField.fixedField (Subgroup.zpowers (σ ^ m))
  have hσm : ∀ y : N, ((σ ^ m) y : M) = (x ^ m) (y : M) := by
    intro y
    have h := AlgEquiv.restrictNormal_commutes (x ^ m) N y
    rw [show (x ^ m).restrictNormal N = σ ^ m from map_pow (AlgEquiv.restrictNormalHom N) x m] at h
    exact h
  have hfix : ∀ z : M, z ∈ F1 ↔ (∀ h ∈ H, h z = z) ∧ (x ^ m) z = z := by
    intro z
    constructor
    · intro hz
      rw [IntermediateField.mem_fixedField_iff] at hz
      exact ⟨fun h hh => hz h (Subgroup.mem_sup_right hh),
        hz _ (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))⟩
    · rintro ⟨hH, hx⟩
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      have hle : Subgroup.closure {x ^ m} ⊔ H ≤ MulAction.stabilizer (towerGaloisGroup₂ k L A l S) z := by
        refine sup_le ((Subgroup.closure_le _).2 ?_) (fun h hh => hH h hh)
        rintro _ rfl; exact hx
      exact hle hg
  have hN : ∀ z : M, z ∈ N ↔ ∀ h ∈ H, h z = z := fun z => IntermediateField.mem_fixedField_iff H z
  have hF2 : ∀ y : N, y ∈ F2 ↔ (σ ^ m) y = y := by
    intro y
    rw [IntermediateField.mem_fixedField_iff]
    constructor
    · intro h; exact h _ (Subgroup.mem_zpowers _)
    · intro h g hg
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      have h2 : ∀ j : ℤ, ((σ ^ m) ^ j) y = y := by
        intro j
        induction j using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
        | pred i ih =>
          rw [zpow_sub_one, AlgEquiv.mul_apply]
          have h3 : ((σ ^ m)⁻¹) y = y := by
            conv_lhs => rw [← h]
            exact AlgEquiv.symm_apply_apply _ y
          rw [h3, ih]
      exact h2 j
  let e : F2 ≃+* F1 :=
    { toFun := fun y => ⟨((y : N) : M), (hfix _).2 ⟨(hN _).1 (y : N).2, by
          rw [← hσm]; exact congrArg Subtype.val ((hF2 _).1 y.2)⟩⟩
      invFun := fun z => ⟨⟨(z : M), (hN _).2 ((hfix _).1 z.2).1⟩, (hF2 _).2 (Subtype.ext (by
          rw [hσm]; exact ((hfix _).1 z.2).2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra k F1 := (grdOneIota (k₁ := k) F1).toAlgebra
  letI : Algebra k F2 := ((algebraMap L F2).comp (algebraMap k L)).toAlgebra
  constructor
  · intro h
    unfold fixedFieldHasGenusEq
    unfold grdOneGen at h
    exact isGenus_of_ringEquiv (RingEquiv.refl k) e.symm (fun c => rfl) h
  · intro h
    unfold fixedFieldHasGenusEq at h
    unfold grdOneGen
    exact isGenus_of_ringEquiv (RingEquiv.refl k) e (fun c => rfl) h
