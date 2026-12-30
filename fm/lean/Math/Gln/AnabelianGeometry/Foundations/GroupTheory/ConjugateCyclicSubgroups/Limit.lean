import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement

namespace PadicSections
namespace G

theorem conjugateOfFiniteQuotients_holds : ConjugateOfFiniteQuotients := by
  intro P _ _ _ _ _ _ x y h
  let t : OpenNormalSubgroup P → Set P :=
    fun N => {g | (g * x * g⁻¹)⁻¹ * y ∈ (N.toOpenSubgroup : Set P)}
  have htc : ∀ N, IsClosed (t N) := fun N =>
    (N.toOpenSubgroup.isClosed).preimage (by fun_prop)
  have htn : ∀ N, (t N).Nonempty := by
    intro N
    have : (N.toSubgroup).Normal := N.isNormal'
    obtain ⟨c, hc⟩ := isConj_iff.mp (h N.toSubgroup N.isOpen')
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨c, ?_⟩
    have : ((c * x * c⁻¹ : P) : P ⧸ N.toSubgroup) = (y : P ⧸ N.toSubgroup) := by
      simpa using hc
    exact QuotientGroup.eq.mp this
  have htd : Directed (· ⊇ ·) t := by
    intro N₁ N₂
    refine ⟨N₁ ⊓ N₂, ?_, ?_⟩
    · intro g hg
      exact (show (N₁ ⊓ N₂ : OpenNormalSubgroup P) ≤ N₁ from inf_le_left) hg
    · intro g hg
      exact (show (N₁ ⊓ N₂ : OpenNormalSubgroup P) ≤ N₂ from inf_le_right) hg
  have : Nonempty (OpenNormalSubgroup P) :=
    ⟨(ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_univ (Set.mem_univ (1 : P))).choose⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn
    (fun N => (htc N).isCompact) htc
  rw [Set.mem_iInter] at hg
  have hz : (g * x * g⁻¹)⁻¹ * y = 1 := by
    by_contra hne
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := (g * x * g⁻¹)⁻¹ * y)) (by simpa [eq_comm] using hne)
    exact hH (hg H) rfl
  exact isConj_iff.mpr ⟨g, inv_mul_eq_one.mp hz⟩

end G
end PadicSections
