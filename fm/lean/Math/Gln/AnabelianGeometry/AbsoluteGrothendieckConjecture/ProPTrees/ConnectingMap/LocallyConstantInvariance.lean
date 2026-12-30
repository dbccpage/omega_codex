import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Defs

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
noncomputable section

theorem exists_openNormal_invariant_of_isLocallyConstant_prod {F A : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (f : F × F → A) (hf : IsLocallyConstant f) :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ U.Normal ∧
      ∀ x y, ∀ u ∈ U, ∀ u' ∈ U, f (x * u, y * u') = f (x, y) := by
  classical
  have hloc : ∀ q : F × F, ∃ W : OpenNormalSubgroup F, ∀ a ∈ (W : Subgroup F), ∀ b ∈ (W : Subgroup F),
      f (q.1 * a, q.2 * b) = f q := by
    intro q
    have hO : IsOpen ((fun z : F × F => (q.1 * z.1, q.2 * z.2)) ⁻¹' (f ⁻¹' {f q})) :=
      (hf.isOpen_fiber _).preimage ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd))
    obtain ⟨S, T, hS, hT, h1S, h1T, hST⟩ := isOpen_prod_iff.mp hO 1 1 (by simp)
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hS.inter hT)
      ⟨h1S, h1T⟩
    refine ⟨W, fun a ha b hb => ?_⟩
    have := hST (show (a, b) ∈ S ×ˢ T from ⟨(hW ha).1, (hW hb).2⟩)
    simpa using this
  choose W hW using hloc
  have hcov : (Set.univ : Set (F × F)) ⊆ ⋃ q : F × F,
      (fun z : F × F => (q.1⁻¹ * z.1, q.2⁻¹ * z.2)) ⁻¹' ((W q : Set F) ×ˢ (W q : Set F)) := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z, by simp⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun q =>
    ((W q).isOpen'.prod (W q).isOpen').preimage ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd))) hcov
  let U : Subgroup F := ⨅ q : s, ((W q : OpenNormalSubgroup F) : Subgroup F)
  have hUW : ∀ q ∈ s, U ≤ (W q : Subgroup F) := fun q hq => iInf_le (fun q : s => ((W q : OpenNormalSubgroup F) : Subgroup F)) ⟨q, hq⟩
  refine ⟨U, ?_, Subgroup.normal_iInf_normal (fun q => (W q).isNormal'), fun x y u hu u' hu' => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun q => (W q).isOpen'
  · obtain ⟨q, hq, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (x, y)))
    have hxy : q.1⁻¹ * x ∈ ((W q : OpenNormalSubgroup F) : Subgroup F) ∧
        q.2⁻¹ * y ∈ ((W q : OpenNormalSubgroup F) : Subgroup F) := hxy
    have h1 := (hW q) _ hxy.1 _ hxy.2
    have h2 := (hW q) _ ((W q : Subgroup F).mul_mem hxy.1 (hUW q hq hu))
      _ ((W q : Subgroup F).mul_mem hxy.2 (hUW q hq hu'))
    have e3 : q.1 * (q.1⁻¹ * x * u) = x * u := by group
    have e4 : q.2 * (q.2⁻¹ * y * u') = y * u' := by group
    rw [e3, e4] at h2
    rw [mul_inv_cancel_left, mul_inv_cancel_left] at h1
    rw [h2, h1]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
