import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.Reduction

noncomputable section

namespace PadicSections
namespace G

theorem nf0GenL_of_frob (h : Nf0DenFrob) : Nf0GenL := by
  intro l n hl hn K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' c c' S hH
  set L := Subgroup.closure ((fun t => t.1) '' GenusZeroNumberField.FrobeniusMatches π π' c c' S ∪ GenusZeroNumberField.CentralisingLiftSet π π') with hL
  have key : ∀ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) → N.Normal →
      ∀ g, ∃ x ∈ L, x⁻¹ * g ∈ N := by
    intro N hN hNn g
    obtain ⟨u, hu, huS, j, -, hj⟩ := h K N hN hNn g S hH.2.2.2.2.2.2.2.1
    obtain ⟨gw, be, hf, hm⟩ := hH.2.2.2.2.2.2.2.2 u hu huS
    have hgL : gw ∈ L :=
      Subgroup.subset_closure (Or.inl ⟨(gw, be, GenusZeroNumberField.nrm u), ⟨u, hu, huS, hf, rfl, hm⟩, rfl⟩)
    refine ⟨gw ^ j, L.pow_mem hgL j, ?_⟩
    have := N.inv_mem (hj gw hf)
    simpa using this
  unfold GenusZeroNumberField.Gen
  rw [eq_top_iff]
  intro g _
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
  intro U hU hgU
  have hV : IsOpen ((fun x => g * x) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨Nn, hNn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV
    (by simpa using hgU)
  obtain ⟨x, hx, hxN⟩ := key Nn.toSubgroup Nn.isOpen' inferInstance g
  refine ⟨x, ?_, hx⟩
  have h1 : g⁻¹ * x ∈ Nn.toSubgroup := by
    have := Nn.toSubgroup.inv_mem hxN
    simpa using this
  have h2 := hNn h1
  simpa using h2

end G
end PadicSections
