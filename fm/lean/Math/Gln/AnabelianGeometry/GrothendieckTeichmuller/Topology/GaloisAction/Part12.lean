import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private def CosetConditionSet {H A κ : Type} [Group H] (u : κ → A → H) (W : κ → Set H) (N : Subgroup H) :
    Set A :=
  {a | ∀ k, ∃ w ∈ W k, (u k a)⁻¹ * w ∈ N}

theorem limit_holds₂ : GaloisActionLimitStatement := by
  intro H _ _ _ _ _ A κ _ C u W hC hu hW hyp
  have hclosed : ∀ N : OpenNormalSubgroup H, IsClosed (CosetConditionSet u W (N : Subgroup H)) := by
    intro N
    have he : CosetConditionSet u W (N : Subgroup H) = ⋂ k, u k ⁻¹'
        ((QuotientGroup.mk : H → H ⧸ (N : Subgroup H)) ⁻¹' (QuotientGroup.mk '' W k)) := by
      ext a
      simp only [CosetConditionSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_image]
      refine forall_congr' fun k => ?_
      constructor
      · rintro ⟨w, hw, hm⟩
        exact ⟨w, hw, (QuotientGroup.eq.mpr hm).symm⟩
      · rintro ⟨w, hw, hq⟩
        exact ⟨w, hw, QuotientGroup.eq.mp hq.symm⟩
    rw [he]
    have := QuotientGroup.discreteTopology N.isOpen
    exact isClosed_iInter fun k =>
      ((isClosed_discrete (α := H ⧸ (N : Subgroup H)) (QuotientGroup.mk '' W k)).preimage
        continuous_quot_mk).preimage (hu k)
  have hne : ∀ N : OpenNormalSubgroup H, (C ∩ CosetConditionSet u W (N : Subgroup H)).Nonempty := by
    intro N
    have := QuotientGroup.discreteTopology N.isOpen
    have : Finite (H ⧸ (N : Subgroup H)) := finite_of_compact_of_discrete
    let ρ : H →ₜ* H ⧸ (N : Subgroup H) := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
    obtain ⟨c, hc, hk⟩ := hyp (H ⧸ (N : Subgroup H)) ρ
    refine ⟨c, hc, fun k => ?_⟩
    obtain ⟨w, hw, hq⟩ := hk k
    exact ⟨w, hw, QuotientGroup.eq.mp hq.symm⟩
  by_contra hcon
  push Not at hcon
  have hempty : (C ∩ ⋂ N : OpenNormalSubgroup H, CosetConditionSet u W (N : Subgroup H)) = ∅ := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
    intro hc hall
    obtain ⟨k, hk⟩ := hcon c hc
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (U := (fun y => u k c * y) ⁻¹' (W k)ᶜ)
      ((hW k).isOpen_compl.preimage (continuous_const_mul _)) (by simpa using hk)
    obtain ⟨w, hw, hm⟩ := hall N k
    have h1 := hN hm
    simp only [Set.mem_preimage, Set.mem_compl_iff, mul_inv_cancel_left] at h1
    exact h1 hw
  have : Nonempty (OpenNormalSubgroup H) :=
    ⟨{ toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => OpenSubgroup.mem_top _⟩ }⟩
  have hdir : Directed (· ⊇ ·) fun N : OpenNormalSubgroup H => CosetConditionSet u W (N : Subgroup H) := by
    intro N N'
    refine ⟨N ⊓ N', fun a ha k => ?_, fun a ha k => ?_⟩
    · obtain ⟨w, hw, hm⟩ := ha k
      exact ⟨w, hw, (Subgroup.mem_inf.mp hm).1⟩
    · obtain ⟨w, hw, hm⟩ := ha k
      exact ⟨w, hw, (Subgroup.mem_inf.mp hm).2⟩
  obtain ⟨N, hN⟩ := hC.elim_directed_family_closed _ hclosed (Set.disjoint_iff_inter_eq_empty.2 hempty) hdir
  exact (hne N).ne_empty hN.inter_eq

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
