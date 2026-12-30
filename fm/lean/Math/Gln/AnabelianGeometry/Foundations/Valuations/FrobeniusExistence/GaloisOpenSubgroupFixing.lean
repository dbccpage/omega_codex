import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

private theorem galoisGroup_fixes_perfectClosure (E : Type) [Field E] (τ : HE.GK E) (x : HE.Cl E)
    (hx : x ∈ perfectClosure E (HE.Cl E)) : τ x = x := by
  have h := Subsingleton.elim ((τ : HE.Cl E →ₐ[E] HE.Cl E).comp (perfectClosure E (HE.Cl E)).val)
    (perfectClosure E (HE.Cl E)).val
  exact congrArg (fun g => g ⟨x, hx⟩) h

theorem algEquiv_fixes_adjoin_of_fixes {E C : Type} [Field E] [Field C] [Algebra E C] (g : C ≃ₐ[E] C)
    (t : Set C) (ht : ∀ a ∈ t, g a = a) : ∀ x ∈ adjoin E t, g x = x := by
  have hz : Subgroup.zpowers g ≤ (adjoin E t).fixingSubgroup := by
    rw [← IntermediateField.le_iff_le, IntermediateField.adjoin_le_iff]
    intro a ha
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    clear hf
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, AlgEquiv.mul_apply, ht a ha, ih]
    | pred i ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have : g⁻¹ a = a := by
          conv_lhs => rw [← ht a ha]
          exact g.symm_apply_apply a
        rw [this, ih]
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hz (Subgroup.mem_zpowers g)) x hx

theorem exists_fixingSubgroup_eq_of_isOpen (K : Type) [Field K] (H : Subgroup (HE.GK K)) (hH : IsOpen (H : Set (HE.GK K))) :
    ∃ F : IntermediateField K (HE.Cl K), FiniteDimensional K F ∧ F.fixingSubgroup = H := by
  let P : IntermediateField K (HE.Cl K) := perfectClosure K (HE.Cl K)
  have : Algebra.IsAlgebraic P (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) P
  have : Algebra.IsSeparable P (HE.Cl K) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal P (HE.Cl K) := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have : IsGalois P (HE.Cl K) := ⟨⟩
  let f : (HE.Cl K ≃ₐ[P] HE.Cl K) →* HE.GK K :=
    { toFun := fun σ => σ.restrictScalars K
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun τ =>
    ⟨{ τ with commutes' := fun r => galoisGroup_fixes_perfectClosure K τ _ r.2 }, AlgEquiv.ext fun _ => rfl⟩
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one]
    intro A hA
    rw [krullTopology_mem_nhds_one_iff] at hA
    obtain ⟨L, hLf, hLA⟩ := hA
    obtain ⟨S, hS⟩ : L.FG := essFiniteType_iff.1 inferInstance
    have hle : ∀ x ∈ L, x ∈ adjoin P (S : Set (HE.Cl K)) := by
      intro x hx
      rw [← hS] at hx
      exact (adjoin_le_iff (T := (adjoin P (S : Set (HE.Cl K))).restrictScalars K)).2
        (subset_adjoin P _) hx
    have : FiniteDimensional P (adjoin P (S : Set (HE.Cl K))) :=
      finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    rw [Filter.mem_map]
    refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff P (HE.Cl K) _).2
      ⟨adjoin P (S : Set (HE.Cl K)), inferInstance, subset_rfl⟩) ?_
    intro σ hσ
    apply hLA
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    exact hσ x (hle x hx)
  let H' : Subgroup (HE.Cl K ≃ₐ[P] HE.Cl K) := H.comap f
  have hH' : IsOpen (H' : Set (HE.Cl K ≃ₐ[P] HE.Cl K)) := hH.preimage hcont
  have hcl : IsClosed (H' : Set (HE.Cl K ≃ₐ[P] HE.Cl K)) := Subgroup.isClosed_of_isOpen H' hH'
  let L : IntermediateField P (HE.Cl K) := fixedField H'
  have hfix : L.fixingSubgroup = H' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H', hcl⟩
  have hfinL : FiniteDimensional P L := (InfiniteGalois.isOpen_iff_finite L).1 (by
    show IsOpen L.fixingSubgroup.carrier
    rw [hfix]; exact hH')
  obtain ⟨T, hT⟩ : L.FG := essFiniteType_iff.1 inferInstance
  refine ⟨adjoin K (T : Set (HE.Cl K)),
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  ext σ
  obtain ⟨σ', rfl⟩ := hsurj σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  show _ ↔ σ' ∈ H'
  rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    rw [← hT] at hx
    exact algEquiv_fixes_adjoin_of_fixes σ' _ (fun a ha => h a (subset_adjoin K _ ha)) x hx
  · intro h x hx
    have hT' : ∀ a ∈ (T : Set (HE.Cl K)), σ' a = a := by
      intro a ha
      exact h a (by rw [← hT]; exact subset_adjoin P _ ha)
    exact algEquiv_fixes_adjoin_of_fixes (f σ') _ (fun a ha => hT' a ha) x hx

end G
end PadicSections

end
