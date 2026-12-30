import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.VertexGroupConjugates

namespace AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section

variable {p : ℕ} [Fact p.Prime]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n g : ℕ} {G : CuspidalGraphOfGroups F k n}
  {α β : Fin g → F} {x : Fin n → F}

def memConjFlagGroup (G : CuspidalGraphOfGroups F k n) (z : F) : Prop := ∃ (b : GraphFlag k n) (t : F), z ∈ Cyc (t * G.y b * t⁻¹)

theorem exists_retraction_doubleGraphTargetGenerator_eq {D : Type} [Group D] {i i' : F →* D} {r : D →* F} (hr : ∀ z, r (i z) = z)
    (hr' : ∀ z, r (i' z) = z) (E : Fin (k + k + n)) : ∃ b, r (doubleGraphTargetGenerator G i i' E) = G.y b := by
  induction E using Fin.addCases with
  | left E1 =>
    induction E1 using Fin.addCases with
    | left e => exact ⟨Sum.inl (e, true), by simp only [doubleGraphTargetGenerator, Fin.append_left, hr, CuspidalGraphOfGroups.c]⟩
    | right e => exact ⟨Sum.inl (e, true), by simp only [doubleGraphTargetGenerator, Fin.append_left, Fin.append_right, hr', CuspidalGraphOfGroups.c]⟩
  | right l => exact ⟨Sum.inr l, by simp only [doubleGraphTargetGenerator, Fin.append_right, hr']⟩

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem key_mem_vertexGroup_of_conj_mem (hPT : PT_Cut p) (hP : ProP p F) (hM : MarkSys p α β x) (hG : G.Good p x g)
    {v : Fin (G.r + 1)} {z f : F} (hz : z ∈ G.D v) (hf : f⁻¹ * z * f ∈ G.D v) (hN : ¬ memConjFlagGroup G z) :
    f ∈ G.D v := by
  have hn : 1 ≤ n := hM.1
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  choose dj hdj using fun l => isConj_iff.1 (hG.2.2.2.2.2.2 l)
  obtain ⟨V, _, _, _, _, _, _, o, tt, w, hT, hst, -, -⟩ := exists_doubleGraph_tree hPT hD hG hn dj hdj
  have hr := hD.2.2.2.2.2.1
  have hmem : ∀ d ∈ G.D v, i d • w (Fin.castAdd _ v) = w (Fin.castAdd _ v) := fun d hd => by
    rw [← mem_stabilizer_iff, hst, doubleVertexGroup_castAdd]
    exact ⟨d, hd, rfl⟩
  by_cases h : w (Fin.castAdd _ v) = i f • w (Fin.castAdd _ v)
  · have h1 : i f ∈ stabilizer D (w (Fin.castAdd _ v)) := h.symm
    rw [hst, doubleVertexGroup_castAdd] at h1
    obtain ⟨d, hd, he⟩ := h1
    have e : d = f := by rw [← hr d, he, hr]
    exact e ▸ hd
  · have hle : ∀ a : V, i z • a = a → Cyc (i z) ≤ stabilizer D a := fun a ha =>
      Subgroup.topologicalClosure_minimal _ (by rwa [Subgroup.zpowers_le])
        (isClosed_eq (continuous_id.smul continuous_const) continuous_const)
    have h2 : i z • i f • w (Fin.castAdd _ v) = i f • w (Fin.castAdd _ v) := by
      have h3 := hmem _ hf
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff] at h3
      exact h3
    obtain ⟨⟨E, q⟩, -, he⟩ := ProPTreeDecomposition.Top.fixesTwoVerticesFixesEdge_holds p D _ (doubleGraphTargetGenerator G i i') V o tt hD.1 hT (Cyc (i z)) _ _
      (Subgroup.isClosed_topologicalClosure _) h (fun a ha => ⟨hle _ (hmem z hz) ha, hle _ h2 ha⟩)
    exfalso
    induction q using QuotientGroup.induction_on with
    | H s =>
      have h4 : (⟨E, QuotientGroup.mk (i z * s)⟩ : procyclicCosetSpace (doubleGraphTargetGenerator G i i')) = ⟨E, QuotientGroup.mk s⟩ :=
        he (i z) (grp_self _)
      have h5 := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj h4).2).symm
      have h6 := grp_map_mem r hD.2.2.2.2.1 h5
      obtain ⟨b, hb⟩ := exists_retraction_doubleGraphTargetGenerator_eq (G := G) hr hD.2.2.2.2.2.2.1 E
      rw [hb, map_mul, map_mul, map_inv, hr, ← mul_assoc] at h6
      exact hN ⟨b, r s, (mem_cyc_conj_iff₂ _ _ _).2 h6⟩
end
end AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
