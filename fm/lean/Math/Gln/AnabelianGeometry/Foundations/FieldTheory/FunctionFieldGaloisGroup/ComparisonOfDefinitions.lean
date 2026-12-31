import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G

variable {E : Type} [Field E]

theorem closureAutGroup_eq_absoluteGaloisGroup : GaloisClosureAutGroup E (HE.Cl E) = HE.GK E := rfl

theorem valuationSubringImage_eq_act (g : HE.GK E) (W : ValuationSubring (HE.Cl E)) :
    ValuationSubringImage g W = HE.act g W := rfl

theorem fixesValuationSubring_closure_iff (g : HE.GK E) (W : ValuationSubring (HE.Cl E)) :
    FixesValuationSubring g W ↔ ∀ a, g a ∈ W ↔ a ∈ W := fixesValuationSubring_iff

theorem isInertiaElement_iff_inertAt (g : HE.GK E) (W : ValuationSubring (HE.Cl E)) :
    IsInertiaElement g W ↔ HE.InertAt g W := by
  unfold IsInertiaElement HE.InertAt
  rw [fixesValuationSubring_iff]

theorem mem_geometricGroup_iff_mem_barPart (p : ℕ) (g : HE.GK E) :
    g ∈ GeometricAutSubgroup p E (HE.Cl E) ↔ g ∈ HE.barPart (K := E) p ⊤ := by
  show (∀ a, IsFrobeniusPeriodicConstant p (HE.Cl E) a → g a = a) ↔ (g ∈ (⊤ : Subgroup (HE.GK E)) ∧ _)
  simp only [Subgroup.mem_top, true_and]
  rfl

private theorem galois_zpow_apply_eq_of_apply_eq (h : HE.GK E) (a : HE.Cl E) (ha : h a = a) :
    ∀ m : ℤ, (h ^ m) a = a := by
  intro m
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, AlgEquiv.mul_apply, ha, ih]
  | pred i ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have : h⁻¹ a = a := by
        conv_lhs => rw [← ha]
        exact h.symm_apply_apply a
      rw [this, ih]

private theorem mem_fixingSubgroup_adjoin_of_forall_apply_eq (h : HE.GK E) (t : Set (HE.Cl E)) (ht : ∀ a ∈ t, h a = a) :
    h ∈ (IntermediateField.adjoin E t).fixingSubgroup := by
  have hz : Subgroup.zpowers h ≤ (IntermediateField.adjoin E t).fixingSubgroup := by
    rw [← IntermediateField.le_iff_le, IntermediateField.adjoin_le_iff]
    intro a ha
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    exact galois_zpow_apply_eq_of_apply_eq h a (ht a ha) m
  exact hz (Subgroup.mem_zpowers h)

theorem proL_iff_isProPrimeElement (r : ℕ) (g : HE.GK E) : HE.IsProLElement r g ↔ IsProPrimeElement r g := by
  constructor
  · intro h a
    have hfin : FiniteDimensional E (IntermediateField.adjoin E ({a} : Set (HE.Cl E))) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := E) a)
    obtain ⟨n, hn⟩ := h _
      (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin E ({a} : Set (HE.Cl E))))
    refine ⟨n, ?_⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hn a
      (IntermediateField.mem_adjoin_simple_self E a)
  · intro h N hN
    have h1 : (N : Set (HE.GK E)) ∈ nhds 1 := hN.mem_nhds N.one_mem
    obtain ⟨F, hF, hsub⟩ := (krullTopology_mem_nhds_one_iff E (HE.Cl E) _).mp h1
    obtain ⟨t, ht⟩ := F.fg_of_fg_toSubalgebra
      (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.mp hF))
    choose k hk using fun a : HE.Cl E => h a
    refine ⟨t.sup k, hsub ?_⟩
    rw [← ht]
    apply mem_fixingSubgroup_adjoin_of_forall_apply_eq
    intro a ha
    exact isProPrimeElement_up (hk a) _ (Finset.le_sup ha)

theorem isFiniteFunctionFieldSetting_closure (p : ℕ) (ka : Type) [Field ka] [Algebra ka E] (hp : p.Prime)
    (hfin : Finite ka) (hc : CharP ka p) (hE : B.IsFunField ka E) :
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) :=
  ⟨hp, hfin, hc, hE, inferInstance⟩

end G
end PadicSections
