import Gln.AnabelianGeometry.Foundations.FreeProPGroup.BurnsideBasisGeneration

namespace PadicSections
namespace U

open Subgroup

theorem FreeGenBurnside.burnside : FreeGen.Burnside := by
  intro p _ F _ _ hP ι x hx
  have := hP.grp
  have := hP.compact
  have := hP.td
  set K : Subgroup F := Subgroup.closure (Set.range x) with hK
  rw [dense_iff_closure_eq]
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, g ∉ _root_.closure (K : Set F) := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_of_forall h)
  rw [mem_closure_iff] at hg
  push Not at hg
  obtain ⟨o, ho, hgo, hoK⟩ := hg
  have hU : IsOpen ((fun y => g * y) ⁻¹' o) := ho.preimage (continuous_const_mul g)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa using hgo)
  have hfin : Finite (F ⧸ (N : Subgroup F)) :=
    quotient_finite_of_isOpen _ N.isOpen'
  have hpg : IsPGroup p (F ⧸ (N : Subgroup F)) := hP.pgroup _ N.isOpen'
  have hH : K.map (QuotientGroup.mk' (N : Subgroup F)) ≠ ⊤ := by
    intro htop
    have hm : ((g : F ⧸ (N : Subgroup F))) ∈ K.map (QuotientGroup.mk' (N : Subgroup F)) :=
      htop ▸ mem_top _
    obtain ⟨k, hk, hkg⟩ := hm
    have hn : g⁻¹ * k ∈ (N : Subgroup F) :=
      QuotientGroup.eq.mp (by simpa using hkg.symm)
    have ho' : g * (g⁻¹ * k) ∈ o := hN hn
    rw [mul_inv_cancel_left] at ho'
    exact (Set.eq_empty_iff_forall_notMem.mp hoK) k ⟨ho', hk⟩
  obtain ⟨χ0, hχ0, q, hq⟩ :=
    FreeGenBurnside.finite_char p (F ⧸ (N : Subgroup F)) hpg _ hH
  let χ := χ0.comp (QuotientGroup.mk' (N : Subgroup F))
  have hker : IsOpen (χ.ker : Set F) := by
    refine Subgroup.isOpen_mono (H₁ := (N : Subgroup F)) (fun n hn => ?_) N.isOpen'
    simp [χ, (QuotientGroup.eq_one_iff n).mpr hn]
  have hall := hx χ hker (fun i => hχ0 _ ⟨x i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩)
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  exact hq (by simpa [χ] using hall r)

end U
end PadicSections
