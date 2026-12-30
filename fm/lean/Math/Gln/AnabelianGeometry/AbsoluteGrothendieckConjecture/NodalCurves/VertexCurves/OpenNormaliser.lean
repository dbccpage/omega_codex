import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section

theorem exists_open_subgroup_normalising {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [TotallyDisconnectedSpace K] (Kn : Subgroup K) [Kn.Normal] (V : Subgroup Kn)
    (hV : IsOpen (V : Set Kn)) : ∃ N : Subgroup K, IsOpen (N : Set K) ∧
      ∀ e ∈ N, ∀ u : Kn, u ∈ V → ∀ y : Kn, (y : K) = e * u * e⁻¹ → y ∈ V := by
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 hV
  have h1 : (1 : K) ∈ O := by
    have : (1 : Kn) ∈ (V : Set Kn) := V.one_mem
    rw [← hOV] at this
    exact this
  obtain ⟨C, hC, h1C, hCO⟩ := compact_exists_isClopen_in_isOpen hO h1
  obtain ⟨W, hW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hC h1C
  refine ⟨(W : Subgroup K).normalCore, AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.isOpen_normalCore_of_isOpen₄ _ W.isOpen, fun e he u hu y hy => ?_⟩
  have hN := Subgroup.normalCore_normal (W : Subgroup K)
  have hq : e * (u : K) * e⁻¹ * (u : K)⁻¹ ∈ (W : Subgroup K).normalCore := by
    have h2 : (u : K) * e⁻¹ * (u : K)⁻¹ ∈ (W : Subgroup K).normalCore :=
      hN.conj_mem _ ((W : Subgroup K).normalCore.inv_mem he) u
    have h3 := (W : Subgroup K).normalCore.mul_mem he h2
    rwa [show e * ((u : K) * e⁻¹ * (u : K)⁻¹) = e * (u : K) * e⁻¹ * (u : K)⁻¹ by group] at h3
  have hqK : e * (u : K) * e⁻¹ * (u : K)⁻¹ ∈ Kn := by
    rw [← hy]
    exact Kn.mul_mem y.2 (Kn.inv_mem u.2)
  have hqV : (⟨_, hqK⟩ : Kn) ∈ V := by
    have h4 : e * (u : K) * e⁻¹ * (u : K)⁻¹ ∈ O :=
      hCO (hW (Subgroup.normalCore_le (W : Subgroup K) hq))
    show (⟨_, hqK⟩ : Kn) ∈ (V : Set Kn)
    rw [← hOV]
    exact h4
  have e1 : y = (⟨_, hqK⟩ : Kn) * u := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hy]
    group
  rw [e1]
  exact V.mul_mem hqV hu

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
