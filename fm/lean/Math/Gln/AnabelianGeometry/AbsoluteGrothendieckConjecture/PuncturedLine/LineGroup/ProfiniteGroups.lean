import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Tactic.Group

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
noncomputable section

theorem totallyDisconnected_quotient_of_isClosed {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [TotallyDisconnectedSpace A] (N : Subgroup A) [N.Normal] (hN : IsClosed (N : Set A)) :
    TotallyDisconnectedSpace (A ⧸ N) := by
  have hI := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := A) ⟨N, hN⟩
  have : TotallySeparatedSpace (A ⧸ N) := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro y y' hyy'
    induction y using QuotientGroup.induction_on with | _ a => ?_
    induction y' using QuotientGroup.induction_on with | _ b => ?_
    have hab : a⁻¹ * b ∉ N := fun h => hyy' (QuotientGroup.eq.2 h)
    obtain ⟨W, hWo, hNW, hW⟩ : ∃ W : Subgroup A, IsOpen (W : Set A) ∧ N ≤ W ∧ a⁻¹ * b ∉ W := by
      by_contra hc
      push Not at hc
      refine hab ?_
      have h1 : a⁻¹ * b ∈ ((⟨N, hN⟩ : ClosedSubgroup A) : Subgroup A) := by
        rw [hI]
        exact Subgroup.mem_sInf.2 fun W hW => hc W hW.1 hW.2
      exact h1
    let U : Set (A ⧸ N) := {q | ∃ f : A, (f : A ⧸ N) = q ∧ a⁻¹ * f ∈ W}
    have hpre : ((↑) : A → A ⧸ N) ⁻¹' U = (fun f => a⁻¹ * f) ⁻¹' (W : Set A) := by
      ext f
      constructor
      · rintro ⟨f', hf', hW'⟩
        have h1 := hNW (QuotientGroup.eq.1 hf')
        have h2 := W.mul_mem hW' h1
        rw [mul_assoc, mul_inv_cancel_left] at h2
        exact h2
      · intro hf
        exact ⟨f, rfl, hf⟩
    refine ⟨U, ?_, ⟨a, rfl, by rw [inv_mul_cancel]; exact W.one_mem⟩, ?_⟩
    · rw [← (QuotientGroup.isQuotientMap_mk N).isClopen_preimage]
      have hcl : IsClopen (W : Set A) := ⟨Subgroup.isClosed_of_isOpen _ hWo, hWo⟩
      rw [hpre]
      exact hcl.preimage (continuous_const_mul a⁻¹)
    · intro hb
      have : b ∈ ((↑) : A → A ⧸ N) ⁻¹' U := hb
      rw [hpre] at this
      exact hW this
  infer_instance

theorem exists_open_subgroup_eq_conj_by_small_of_eq_conj {G F F' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [Group F'] [TopologicalSpace F'] (G1 : Subgroup G) (ρ : G1 →* MulAut F) (ρ' : G1 →* MulAut F') (q : F' →* F)
    (hG : IsOpen (G1 : Set G)) (h : Continuous fun z : G1 × F => ρ z.1 z.2)
    (h' : Continuous fun z : G1 × F' => ρ' z.1 z.2) (hq : Continuous q) (hs : Function.Surjective q)
    (hu : ∀ σ : G1, ∃ u : F, ∀ y : F', q (ρ' σ y) = u * ρ σ (q y) * u⁻¹) (U : Subgroup F)
    (hU : IsOpen (U : Set F)) : ∃ H : Subgroup G, IsOpen (H : Set G) ∧
      ∀ σ : G1, (σ : G) ∈ H → ∃ u ∈ U, ∀ y : F', q (ρ' σ y) = u * ρ σ (q y) * u⁻¹ := by
  have : CompactSpace G1 := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hG).isCompact
  let V : Set F := ⋃ z : Subgroup.center F, (fun u => u * (z : F)) ⁻¹' (U : Set F)
  have hV : IsOpen V := isOpen_iUnion fun z => hU.preimage (continuous_mul_const _)
  let C : Set (G1 × F) := (⋂ y : F', {w | q (ρ' w.1 y) = w.2 * ρ w.1 (q y) * w.2⁻¹}) ∩ Prod.snd ⁻¹' Vᶜ
  have hC : IsClosed C := by
    refine IsClosed.inter (isClosed_iInter fun y => isClosed_eq ?_ ?_) (hV.isClosed_compl.preimage continuous_snd)
    · exact hq.comp (h'.comp (continuous_fst.prodMk continuous_const))
    · exact (continuous_snd.mul (h.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd.inv
  have hK : IsClosed ((fun w : G1 × F => (w.1 : G)) '' C) :=
    (hC.isCompact.image (continuous_subtype_val.comp continuous_fst)).isClosed
  have h1 : (1 : G) ∈ ((fun w : G1 × F => (w.1 : G)) '' C)ᶜ := by
    rintro ⟨⟨σ, u⟩, ⟨a1, a2⟩, a3⟩
    obtain rfl : σ = 1 := Subtype.ext a3
    refine a2 (Set.mem_iUnion.2 ⟨⟨u⁻¹, inv_mem (Subgroup.mem_center_iff.2 fun g => ?_)⟩, by simp⟩)
    obtain ⟨y, rfl⟩ := hs g
    have := Set.mem_iInter.1 a1 y
    simp only [Set.mem_setOf_eq, map_one, MulAut.one_apply] at this
    rw [eq_mul_inv_iff_mul_eq] at this
    exact this
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hK.isOpen_compl h1
  refine ⟨H, H.isOpen, fun σ hσ => ?_⟩
  obtain ⟨u, hu⟩ := hu σ
  by_cases hv : u ∈ V
  · obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hv
    refine ⟨u * z, hz, fun y => ?_⟩
    rw [hu, mul_assoc u z, ← Subgroup.mem_center_iff.1 z.2]
    group
  · exact absurd ⟨(σ, u), ⟨Set.mem_iInter.2 hu, hv⟩, rfl⟩ (hH hσ)

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
