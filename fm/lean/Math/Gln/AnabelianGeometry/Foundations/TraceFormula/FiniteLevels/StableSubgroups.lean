import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.OpenNormalSubgroups

namespace PadicSections
namespace G
namespace StableOpenNormalSubgroups

theorem smallStableOpenNormalSubgroups_holds : PadicSections.G.TraceFormulaFiniteLevelParts.SmallStableOpenNormalSubgroups := by
  intro l _ D _ _ _ _ _ d x _ hfree α hα hα' V hV
  have hx := hfree.1
  haveI : Finite (D ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hN0c : IsClosed (V.normalCore : Set D) :=
    V.normalCore_isClosed (Subgroup.isClosed_of_isOpen V hV)
  have hN0o : IsOpen (V.normalCore : Set D) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex V.normalCore hN0c
  have hm0 : V.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  let S : Set (Subgroup D) :=
    {N : Subgroup D | N.Normal ∧ IsOpen (N : Set D) ∧ N.index = V.normalCore.index}
  have hfin : S.Finite := FinitelyManyOpenNormalSubgroups.finite_normal_open_index hx _ hm0
  have hnormalCoreMem : V.normalCore ∈ S := ⟨V.normalCore_normal, hN0o, rfl⟩
  have hcomap : ∀ β : D ≃* D, Continuous β → ∀ N ∈ S, N.comap β.toMonoidHom ∈ S := by
    rintro β hβ N ⟨hN, hO, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · exact Subgroup.Normal.comap hN _
    · rw [Subgroup.coe_comap]; exact hO.preimage hβ
    · rw [Subgroup.index_comap_of_surjective _ β.surjective, hi]
  let U : Subgroup D := ⨅ N ∈ S, N
  have hmemU : ∀ g, g ∈ U ↔ ∀ N ∈ S, g ∈ N := by
    intro g; simp only [U, Subgroup.mem_iInf]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro g hg; exact V.normalCore_le ((hmemU g).mp hg _ hnormalCoreMem)
  · refine ⟨fun n hn g => ?_⟩
    rw [hmemU] at hn ⊢
    intro N hN
    exact hN.1.conj_mem n (hn N hN) g
  · have hU : (U : Set D) = ⋂ N ∈ S, (N : Set D) := by
      ext g; simp only [Set.mem_iInter, SetLike.mem_coe, hmemU]
    rw [hU]; exact hfin.isOpen_biInter (fun N hN => hN.2.1)
  · intro u
    rw [hmemU, hmemU]
    constructor
    · intro h N hN
      have := h _ (hcomap α hα N hN)
      simpa using this
    · intro h N hN
      have := h _ (hcomap α.symm hα' N hN)
      simpa using this

end StableOpenNormalSubgroups
end G
end PadicSections
