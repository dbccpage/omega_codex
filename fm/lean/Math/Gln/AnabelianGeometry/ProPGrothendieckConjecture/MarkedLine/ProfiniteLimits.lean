import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_openNormalSubgroup_coset_subset {U : Set G} (hU : IsOpen U) {a : G} (ha : a ∈ U) :
    ∃ N : OpenNormalSubgroup G, ∀ b : G, (a : G ⧸ N.toSubgroup) = b → b ∈ U := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun x => a * x) ⁻¹' U) (hU.preimage (continuous_const.mul continuous_id)) (by simpa using ha)
  exact ⟨N, fun b hb => by simpa using hN (QuotientGroup.eq.1 hb)⟩

theorem eq_of_forall_openNormalSubgroup_mk_eq {a b : G} (h : ∀ N : OpenNormalSubgroup G, (a : G ⧸ N.toSubgroup) = b) : a = b := by
  by_contra hn
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_coset_subset (U := {b}ᶜ) isOpen_compl_singleton hn
  exact hN b (h N) rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem isLocallyConstant_mk_openNormalSubgroup (N : OpenNormalSubgroup G) : IsLocallyConstant (QuotientGroup.mk' N.toSubgroup) := by
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

theorem exists_continuous_lift_of_compatible_quotients {T : Type} [TopologicalSpace T] (f : ∀ N : OpenNormalSubgroup G, T → G ⧸ N.toSubgroup) (hf : ∀ N, IsLocallyConstant (f N))
    (hc : ∀ N N', N ≤ N' → ∀ t (g : G), g = f N t → g = f N' t) : ∃ F : T → G, Continuous F ∧ ∀ N t, F t = f N t := by
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⊤, (inferInstance : (⊤ : Subgroup G).Normal)⟩⟩
  have h (t : T) : ∃ g : G, ∀ N, g = f N t := by
    have c (N : OpenNormalSubgroup G) : IsClosed {g : G | g = f N t} := (isLocallyConstant_mk_openNormalSubgroup N).isClosed_fiber _
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N => {g : G | g = f N t})
      (fun N N' => ⟨N ⊓ N', hc _ _ inf_le_left t, hc _ _ inf_le_right t⟩) (fun N => QuotientGroup.mk_surjective _) (fun N => (c N).isCompact) c
    exact ⟨g, Set.mem_iInter.1 hg⟩
  choose F hF using h
  refine ⟨F, continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun t ht => ?_, fun N t => hF t N⟩
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_coset_subset hU ht
  filter_upwards [(hf N).eventually_eq t] with s hs using hN _ (by rw [hF, hF, hs])
end ProPGrothendieck.MarkedLine
