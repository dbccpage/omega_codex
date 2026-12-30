import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.Statements

namespace PadicSections
namespace G

theorem profiniteImageBoundFromOpenQuotients_holds : ProfiniteImageBoundFromOpenQuotients := by
  intro G _ _ _ _ _ _ H K X b hH hK hKH hKn hXH hU
  classical
  set Y := X ⊔ K with hY
  by_contra hlt
  push Not at hlt
  have hr0 : K.relIndex Y ≠ 0 := by omega
  haveI : (K.subgroupOf Y).FiniteIndex := ⟨hr0⟩
  haveI : Finite (Y ⧸ K.subgroupOf Y) := Subgroup.finite_quotient_of_finiteIndex
  set Q := Y ⧸ K.subgroupOf Y
  let f : Q → G := fun q => ((Quotient.out q : Y) : G)
  have hfY : ∀ q, f q ∈ Y := fun q => (Quotient.out q).2
  have hfK : ∀ q q', q ≠ q' → (f q)⁻¹ * f q' ∉ K := by
    intro q q' hne hmem
    apply hne
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    change ((Quotient.out q : Y) : Y ⧸ K.subgroupOf Y) = ((Quotient.out q' : Y) : Y ⧸ K.subgroupOf Y)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa using hmem
  haveI : Fintype Q := Fintype.ofFinite Q
  set O : Set G := (H : Set G) ∩
    ⋂ pq ∈ (Finset.univ.filter fun pq : Q × Q => pq.1 ≠ pq.2),
      {v | (f pq.1)⁻¹ * f pq.2 * v⁻¹ ∉ K} with hO
  have hOo : IsOpen O := by
    refine hH.inter (isOpen_biInter_finset fun pq _ => ?_)
    exact hK.isOpen_compl.preimage (continuous_const.mul continuous_inv)
  have h1O : (1 : G) ∈ O := by
    refine ⟨H.one_mem, Set.mem_iInter₂.2 fun pq hpq => ?_⟩
    simp only [Set.mem_ofPred_eq, inv_one, mul_one]
    exact hfK _ _ (Finset.mem_filter.1 hpq).2
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hOo h1O
  set U := K ⊔ V.toSubgroup with hUdef
  have hVH : V.toSubgroup ≤ H := fun v hv => (hV hv).1
  have hUo : IsOpen (U : Set G) := Subgroup.isOpen_mono le_sup_right V.isOpen'
  have hUH : U ≤ H := sup_le hKH hVH
  have hUn : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U := by
    intro h hh u hu
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hu
    have e : h * (y * z) * h⁻¹ = (h * y * h⁻¹) * (h * z * h⁻¹) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hKn h hh y hy))
      (Subgroup.mem_sup_right (V.isNormal'.conj_mem z hz h))
  have hb := hU U hUo le_sup_left hUH hUn
  set Z := X ⊔ U
  have hYZ : Y ≤ Z := sup_le_sup_left le_sup_left X
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  have hUfin : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : (U.subgroupOf Z).FiniteIndex := inferInstance
  haveI : Finite (Z ⧸ U.subgroupOf Z) := Subgroup.finite_quotient_of_finiteIndex
  let g : Q → Z ⧸ U.subgroupOf Z := fun q => ((⟨f q, hYZ (hfY q)⟩ : Z) : Z ⧸ U.subgroupOf Z)
  have hg : Function.Injective g := by
    intro q q' he
    by_contra hne
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at he
    have he' : (f q)⁻¹ * f q' ∈ U := by simpa using he
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 he'
    have hzO := hV hz
    have hmem := Set.mem_iInter₂.1 hzO.2 (q, q') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    apply hmem
    change (f q)⁻¹ * f q' * z⁻¹ ∈ K
    rw [← hyz, mul_inv_cancel_right]
    exact hy
  have hcard := Nat.card_le_card_of_injective g hg
  have e1 : K.relIndex Y = Nat.card Q := rfl
  have e2 : U.relIndex Z = Nat.card (Z ⧸ U.subgroupOf Z) := rfl
  omega

end G
end PadicSections
