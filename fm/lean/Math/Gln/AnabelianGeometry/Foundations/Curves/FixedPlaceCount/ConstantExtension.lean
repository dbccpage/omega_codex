import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.FixedPlaceStatements

noncomputable section

namespace PadicSections
namespace G
namespace GeometricFixesConstants

open B CurveTraceFormula GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

theorem geometric_apply_constant (σ : HE.GK K) (hσ : σ ∈ HE.barPart p ⊤) (c : kk p K) : σ (c : HE.Cl K) = c := by
  have h : kk p K ≤ RingHom.eqLocusField (σ : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    refine (Subfield.closure_le).2 fun x hx => ?_
    exact hσ.2 x hx
  exact h c.2

theorem geometric_apply_of_mem_constantExtension (σ : HE.GK K) (hσ : σ ∈ HE.barPart p ⊤) (a : HE.Cl K) (ha : a ∈ LL p K) :
    σ a = a := by
  have h : LL p K ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    rintro g ⟨n, rfl⟩
    have hx' : σ x = x := geometric_apply_constant σ hσ ⟨x, hx⟩
    show (σ ^ n) x = x
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hx', ih]
    | pred n ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have : σ⁻¹ x = x := by
        conv_lhs => rw [← hx']
        exact AlgEquiv.symm_apply_apply σ x
      rw [this, ih]
  exact (IntermediateField.mem_fixedField_iff _ _).1 (h ha) σ (Subgroup.mem_zpowers σ)

theorem constantExtension_le_of_algebraMap_coe (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']
    (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) : LL p K ≤ L' := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
  have := h ⟨x, hx⟩
  have h2 := (algebraMap (kk p K) L' ⟨x, hx⟩).2
  rw [this] at h2; exact h2

end GeometricFixesConstants
end G
end PadicSections
