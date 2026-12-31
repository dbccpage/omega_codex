import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.BoundedIndex
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.Generators

namespace PadicSections
namespace G

theorem cgStab_holds (l : ℕ) : StableOpenNormalSubgroup l := by
  intro G _ _ _ _ _ d hl hP hd σ hσ V hV
  have hfin : Finite (CgChar l (⊤ : Subgroup G)) := by
    unfold CgD at hd
    exact Nat.finite_of_card_ne_zero (by rw [hd]; exact pow_ne_zero _ hl.ne_zero)
  obtain ⟨X, hX, hgen⟩ := cgStabGen_gen hl hP hfin
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV V.one_mem
  let m := W.toSubgroup.index
  let S : Set (Subgroup G) := {N | N.Normal ∧ IsOpen (N : Set G) ∧ N.index ≤ m}
  have hS : ∀ N ∈ S, N.Normal ∧ N.index ≠ 0 ∧ N.index ≤ m := by
    intro N hN
    obtain ⟨k, hk⟩ := hP N hN.1 hN.2.1
    exact ⟨hN.1, by rw [hk]; exact pow_ne_zero _ hl.ne_zero, hN.2.2⟩
  have hgen' : ∀ N ∈ S, ∀ N' ∈ S, Subgroup.closure X ⊔ (N ⊓ N') = ⊤ := by
    intro N hN N' hN'
    haveI := hN.1
    haveI := hN'.1
    exact hgen _ inferInstance (hN.2.1.inter hN'.2.1)
  have hSf : S.Finite := cgStabFin_finite X hX m S hS hgen'
  have hσ' : Continuous (σ.symm : G → G) :=
    (hσ.homeoOfEquivCompactToT2 (f := σ.toEquiv)).symm.continuous
  have hcomap : ∀ τ : G ≃* G, Continuous τ → ∀ N ∈ S, N.comap τ.toMonoidHom ∈ S := by
    intro τ hτ N hN
    haveI := hN.1
    refine ⟨inferInstance, hN.2.1.preimage hτ, ?_⟩
    rw [Subgroup.index_comap_of_surjective N τ.surjective]
    exact hN.2.2
  have hWS : W.toSubgroup ∈ S := ⟨W.isNormal', W.isOpen', le_refl _⟩
  refine ⟨sInf S, ⟨fun n hn g => Subgroup.mem_sInf.2 fun H hH =>
    hH.1.conj_mem n (Subgroup.mem_sInf.1 hn H hH) g⟩, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_sInf]
    exact hSf.isOpen_biInter fun H hH => hH.2.1
  · intro x hx
    exact hW (Subgroup.mem_sInf.1 hx _ hWS)
  · intro x hx
    exact Subgroup.mem_sInf.2 fun H hH => Subgroup.mem_sInf.1 hx _ (hcomap σ hσ H hH)
  · intro x hx
    exact Subgroup.mem_sInf.2 fun H hH => Subgroup.mem_sInf.1 hx _ (hcomap σ.symm hσ' H hH)

end G
end PadicSections
