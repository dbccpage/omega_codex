import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.FinitePGroupStep

namespace PadicSections
namespace G

theorem ptTwGenusUpA_step {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {l : ℕ} (hl : l.Prime)
    (hP : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a)
    (H H' : Subgroup G) (hH' : IsOpen (H' : Set G)) (hle : H' ≤ H) (hne : H' ≠ H) :
    ∃ R : Subgroup G, H' ≤ R ∧ R ≤ H ∧ H'.relIndex R = l ∧ (H'.subgroupOf R).Normal := by
  have hfi : H'.FiniteIndex := by
    have := H'.quotient_finite_of_isOpen hH'
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, hNn, hNo, hNH⟩ : ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ H' :=
    ⟨H'.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (H'.normalCore_isClosed (Subgroup.isClosed_of_isOpen H' hH')), H'.normalCore_le⟩
  obtain ⟨a, ha⟩ := hP N hNn hNo
  have hfin : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hNo
  have hQ : IsPGroup l (G ⧸ N) := by
    apply IsPGroup.of_card (n := a)
    rw [← ha, Subgroup.index]
  set f := QuotientGroup.mk' N
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hker : f.ker ≤ H' := by rw [QuotientGroup.ker_mk']; exact hNH
  have hkerH : f.ker ≤ H := hker.trans hle
  set C := H.map f
  set K := (H'.map f).subgroupOf C
  have hKC : H'.map f ≤ C := Subgroup.map_mono hle
  have hK : K ≠ ⊤ := by
    intro h
    apply hne
    have h2 : C ≤ H'.map f := by
      intro x hx
      have : (⟨x, hx⟩ : C) ∈ K := h ▸ Subgroup.mem_top _
      exact this
    have : H'.map f = C := le_antisymm hKC h2
    rw [← Subgroup.comap_map_eq_self hker, this, Subgroup.comap_map_eq_self hkerH]
  have hQC : IsPGroup l C := hQ.to_subgroup C
  obtain ⟨K', hle', hidx, hnor⟩ := pGroup_exists_normal_relIndex_prime hl hQC K hK
  set R := (K'.map C.subtype).comap f
  have hKR : H'.map f ≤ K'.map C.subtype := by
    intro x hx
    exact ⟨⟨x, hKC hx⟩, hle' hx, rfl⟩
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rw [← Subgroup.comap_map_eq_self hker]; exact Subgroup.comap_mono hKR
  · intro g hg
    obtain ⟨c, -, hc⟩ := hg
    have : f g ∈ C := hc ▸ c.2
    obtain ⟨g', hg', he⟩ := this
    have : g'⁻¹ * g ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    have := H.mul_mem hg' (hkerH this)
    simpa using this
  · rw [← Subgroup.comap_map_eq_self hker, Subgroup.relIndex_comap,
      Subgroup.map_comap_eq_self_of_surjective hsurj]
    rw [← Subgroup.relIndex_subgroupOf (Subgroup.map_subtype_le K')]
    have hK'e : (K'.map C.subtype).subgroupOf C = K' :=
      Subgroup.comap_map_eq_self_of_injective C.subtype_injective K'
    rw [hK'e]
    exact hidx
  · have hR' : H' ≤ R := by
      rw [← Subgroup.comap_map_eq_self hker]; exact Subgroup.comap_mono hKR
    rw [Subgroup.normal_subgroupOf_iff hR']
    intro h g hh hg
    obtain ⟨c, hc, hce⟩ := hg
    have hfh : f h ∈ H'.map f := ⟨h, hh, rfl⟩
    have hn := (Subgroup.normal_subgroupOf_iff hle').1 hnor ⟨f h, hKC hfh⟩ c hfh hc
    rw [← Subgroup.comap_map_eq_self hker]
    change f (g * h * g⁻¹) ∈ H'.map f
    rw [map_mul, map_mul, map_inv, ← hce]
    exact hn

end G
end PadicSections
