import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupStabilizer

open IntermediateField

namespace PadicSections
namespace G

variable {F A : Type} [Field F] [Field A] [Algebra F A]

theorem exists_finite_adjoin_eq_of_finiteDimensional (E : IntermediateField F A) [FiniteDimensional F E] :
    ∃ t : Set A, t.Finite ∧ adjoin F t = E := by
  have h1 : (⊤ : Submodule F E).FG := Module.Finite.fg_top
  obtain ⟨s, hs⟩ := Subalgebra.fg_of_submodule_fg h1
  refine ⟨E.val '' (s : Set E), (s.finite_toSet).image _, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  · intro x hx
    have h2 : (⟨x, hx⟩ : E) ∈ Algebra.adjoin F (s : Set E) := by rw [hs]; trivial
    have h3 : x ∈ (Algebra.adjoin F (s : Set E)).map E.val := ⟨_, h2, rfl⟩
    rw [AlgHom.map_adjoin] at h3
    exact algebra_adjoin_le_adjoin F _ h3

theorem isOpen_map_fixingSubgroupEquiv [IsAlgClosed A] [Algebra.IsAlgebraic F A] (Fb : IntermediateField F A)
    (M : Subgroup Fb.fixingSubgroup) (hMo : IsOpen (M : Set Fb.fixingSubgroup)) :
    IsOpen ((M.map (fixingSubgroupEquiv Fb).toMonoidHom : Subgroup (A ≃ₐ[Fb] A)) :
      Set (A ≃ₐ[Fb] A)) := by
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 hMo
  have h1 : (1 : A ≃ₐ[F] A) ∈ V := by
    have : (1 : Fb.fixingSubgroup) ∈ (M : Set Fb.fixingSubgroup) := M.one_mem
    rw [← hV] at this
    exact this
  obtain ⟨E, hEf, hEV⟩ := (krullTopology_mem_nhds_one_iff F A V).1 (hVo.mem_nhds h1)
  obtain ⟨t, htf, hte⟩ := exists_finite_adjoin_eq_of_finiteDimensional E
  have : Finite t := htf.to_subtype
  have : Algebra.IsAlgebraic Fb A := Algebra.IsAlgebraic.tower_top (K := F) Fb
  set E' : IntermediateField Fb A := adjoin Fb t
  have : FiniteDimensional Fb E' :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral (R := Fb) x)
  apply Subgroup.isOpen_mono (H₁ := E'.fixingSubgroup) _ (IntermediateField.fixingSubgroup_isOpen E')
  intro σ hσ
  rw [Subgroup.mem_map_equiv]
  set y := (fixingSubgroupEquiv Fb).symm σ
  have hyE : (y : A ≃ₐ[F] A) ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [← hte] at hx
    induction hx using adjoin_induction with
    | mem x hx =>
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (subset_adjoin Fb t hx)
      exact this
    | algebraMap x => exact AlgEquiv.commutes _ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  have : y ∈ (M : Set Fb.fixingSubgroup) := by
    rw [← hV]
    exact hEV hyE
  exact this

end G
end PadicSections
