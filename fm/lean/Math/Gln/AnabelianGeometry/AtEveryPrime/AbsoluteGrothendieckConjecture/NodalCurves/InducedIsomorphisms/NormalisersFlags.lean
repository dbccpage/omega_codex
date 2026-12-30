import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g n k : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem maxCyc_flag_generator_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) (hM : MarkSys p α β x) {G : CuspidalGraphOfGroups F k n} (hS : G.Str p x)
    (hC : G.Cls x) (b : GraphFlag k n) : MaxCyc (G.y b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · have h := maxCyc_conj_of_maxCyc (G.t e)⁻¹ (ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq (as_edge hS e) (hC.1 e).1)
    rwa [show (G.t e)⁻¹ * (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) * (G.t e)⁻¹⁻¹ =
      G.y (Sum.inl (e, false)) by group] at h
  · exact (hC.1 e).1
  · obtain ⟨t, ht⟩ := hS.2.2 j
    exact ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq ht (maxCyc_conj_of_maxCyc t ((cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp F g n α β x hP hM).1 j))

theorem flag_eq_of_conj_in_vertex_group_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) {G : CuspidalGraphOfGroups F k n} (hS : G.Str p x) {b b' : GraphFlag k n}
    (hv : G.vx b' = G.vx b) {d : F} (hd : d ∈ G.D (G.vx b)) (h : Cyc (d * G.y b * d⁻¹) = Cyc (G.y b')) :
    b = b' := by
  obtain ⟨hcl, hM, hz⟩ := hS.1 (G.vx b)
  have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨d1, hd1, e1⟩ := hz ((G.ev _).symm ⟨b, rfl⟩)
  obtain ⟨d2, hd2, e2⟩ := hz ((G.ev _).symm ⟨b', hv⟩)
  simp only [Equiv.apply_symm_apply] at e1 e2
  by_contra hne
  refine (cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp _ _ _ _ _ _ (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP _) hM).2.1 ((G.ev _).symm ⟨b, rfl⟩)
    ((G.ev _).symm ⟨b', hv⟩) (fun h1 => hne (congrArg Subtype.val ((G.ev _).symm.injective h1)))
    ⟨⟨d2 * d * d1⁻¹, mul_mem (mul_mem hd2 hd) (inv_mem hd1)⟩, ?_⟩
  have key : Cyc (G.z _ ((G.ev _).symm ⟨b', hv⟩) : F) =
      Cyc (d2 * d * d1⁻¹ * G.z _ ((G.ev _).symm ⟨b, rfl⟩) * (d2 * d * d1⁻¹)⁻¹) := by
    rw [e2, cyc_conj_eq_cyc_conj _ e1, ← cyc_conj_eq_cyc_conj d2 h]
    congr 1
    group
  exact le_antisymm (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hcl (key ▸ grp_self _)))
    (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hcl (key.symm ▸ grp_self _)))

end

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
