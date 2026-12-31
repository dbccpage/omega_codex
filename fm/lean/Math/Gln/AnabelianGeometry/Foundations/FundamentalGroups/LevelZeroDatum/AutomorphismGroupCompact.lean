import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

open IntermediateField Topology

private theorem apply_eq_self_of_mem_perfectClosure (E : Type) [Field E] (τ : HE.GK E) (x : HE.Cl E)
    (hx : x ∈ perfectClosure E (HE.Cl E)) : τ x = x := by
  have h := Subsingleton.elim ((τ : HE.Cl E →ₐ[E] HE.Cl E).comp (perfectClosure E (HE.Cl E)).val)
    (perfectClosure E (HE.Cl E)).val
  exact congrArg (fun g => g ⟨x, hx⟩) h

theorem absoluteGaloisCompact_holds : PadicSections.G.AbsoluteGaloisCompact := by
  intro E _
  let P : IntermediateField E (HE.Cl E) := perfectClosure E (HE.Cl E)
  have : Algebra.IsAlgebraic P (HE.Cl E) := Algebra.IsAlgebraic.tower_top (K := E) P
  have : Algebra.IsSeparable P (HE.Cl E) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal P (HE.Cl E) := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have : IsGalois P (HE.Cl E) := ⟨⟩
  let f : (HE.Cl E ≃ₐ[P] HE.Cl E) →* HE.GK E :=
    { toFun := fun σ => σ.restrictScalars E
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun τ =>
    ⟨{ τ with commutes' := fun r => apply_eq_self_of_mem_perfectClosure E τ _ r.2 }, AlgEquiv.ext fun _ => rfl⟩
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one]
    intro A hA
    rw [krullTopology_mem_nhds_one_iff] at hA
    obtain ⟨L, hLf, hLA⟩ := hA
    obtain ⟨S, hS⟩ : L.FG := essFiniteType_iff.1 inferInstance
    have hle : ∀ x ∈ L, x ∈ adjoin P (S : Set (HE.Cl E)) := by
      intro x hx
      rw [← hS] at hx
      exact (adjoin_le_iff (T := (adjoin P (S : Set (HE.Cl E))).restrictScalars E)).2
        (subset_adjoin P _) hx
    have : FiniteDimensional P (adjoin P (S : Set (HE.Cl E))) :=
      finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    rw [Filter.mem_map]
    refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff P (HE.Cl E) _).2
      ⟨adjoin P (S : Set (HE.Cl E)), inferInstance, subset_rfl⟩) ?_
    intro σ hσ
    apply hLA
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    exact hσ x (hle x hx)
  exact ⟨by simpa [Set.range_eq_univ.mpr hsurj] using isCompact_univ.image hcont⟩

end G
end PadicSections
