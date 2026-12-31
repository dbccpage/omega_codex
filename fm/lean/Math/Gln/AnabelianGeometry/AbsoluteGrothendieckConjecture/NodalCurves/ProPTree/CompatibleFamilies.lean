import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism Topology
noncomputable section

theorem pt_lift {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    {ι : Type} [Nonempty ι] (N : ι → Subgroup P) [∀ i, (N i).Normal] (ho : ∀ i, IsOpen (N i : Set P))
    (hd : ∀ i j, ∃ k, N k ≤ N i ⊓ N j) (x : ∀ i, P ⧸ N i)
    (compat : ∀ i j, N j ≤ N i → ∀ w : P, (w : P ⧸ N j) = x j → (w : P ⧸ N i) = x i) :
    ∃ w : P, ∀ i, (w : P ⧸ N i) = x i := by
  have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => {w : P | (w : P ⧸ N i) = x i}) ?_ ?_ ?_ ?_
  · obtain ⟨w, hw⟩ := hne
    exact ⟨w, fun i => Set.mem_iInter.1 hw i⟩
  · intro i j
    obtain ⟨k, hk⟩ := hd i j
    refine ⟨k, fun w hw => ?_, fun w hw => ?_⟩
    · exact compat i k (le_trans hk inf_le_left) w hw
    · exact compat j k (le_trans hk inf_le_right) w hw
  · intro i
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (x i)
    exact ⟨w, hw⟩
  · intro i
    exact ((isLocallyConstant_quotientGroup_mk (N i) (ho i)).isClosed_fiber _).isCompact
  · intro i
    exact (isLocallyConstant_quotientGroup_mk (N i) (ho i)).isClosed_fiber _

variable {F : Type} [Group F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n)

theorem pt_cmp_map {P P' : Type} [Group P] [Group P'] (m : P →* P') (φ : ∀ v : Fin (G.r + 1), G.D v →* P)
    (s : Fin k → P) (h : G.Cmp φ s) : G.Cmp (fun v => m.comp (φ v)) (fun e => m (s e)) := by
  intro e
  have := congrArg m (h e)
  simpa only [map_mul, map_inv, map_one, MonoidHom.comp_apply] using this

theorem pt_over_map {P P' : Type} [Group P] [Group P'] (m : P →* P') (φ : ∀ v : Fin (G.r + 1), G.D v →* P)
    (s : Fin k → P) (ψ : F →* P) (q : Fin (G.r + 1) → P) (h : G.Over φ s ψ q) :
    G.Over (fun v => m.comp (φ v)) (fun e => m (s e)) (m.comp ψ) (fun v => m (q v)) := by
  refine ⟨fun v d => ?_, fun e => ?_⟩
  · simp only [MonoidHom.comp_apply, h.1 v d, map_mul, map_inv]
  · simp only [MonoidHom.comp_apply, h.2 e, map_mul, map_inv]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
