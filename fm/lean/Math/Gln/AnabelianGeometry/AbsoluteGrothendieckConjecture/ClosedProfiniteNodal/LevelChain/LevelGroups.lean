import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.LevelChain.Normalisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelGroups.LevelGroups

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain AbsoluteGrothendieck.ProfiniteNodalTheorem.LevelGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank Sv cE)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {g n k r : ℕ}
  {α β : Fin g → π.ker}
  {x : Fin n → π.ker} (hI : In p) (hp : p ≠ 2) (hA : HasCofinalNodeLevels p π α β x) {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N)
  {vx : GraphFlag k n → Fin (r + 1)} {V : Fin (r + 1) → Subgroup π.ker} {X : GraphFlag k n → Subgroup π.ker} {t : Fin k → π.ker}
  (hF : Fam π x N vx V X t)
include hI hp hA h hF

theorem edge_ends_eq_conj_vertices {C V1 V2 : Subgroup π.ker} (hC : C ∈ LevelEdges₂ π x N) (h1 : V1 ∈ LevelVertices₂ π x N) (h2 : V2 ∈ LevelVertices₂ π x N)
    (l1 : C ≤ V1) (l2 : C ≤ V2) : V1 = V2 ∨ ∃ (e : Fin k) (f : π.ker),
      (V1 = cj f (V (vx (Sum.inl (e, true)))) ∧ V2 = cj (f * t e) (V (vx (Sum.inl (e, false))))) ∨
      (V2 = cj f (V (vx (Sum.inl (e, true)))) ∧ V1 = cj (f * t e) (V (vx (Sum.inl (e, false))))) := by
  obtain ⟨W, -, hW⟩ := exists_other_end_of_edge₂ hI hp hA h.1 hC h1 l1
  rcases hW V2 h2 l2 with e2 | e2
  · exact Or.inl e2.symm
  refine Or.inr ?_
  obtain ⟨b, ⟨f, a1, a2⟩, -⟩ := hF.allF V1 h1 C (Or.inl hC) l1
  rcases b with ⟨e, _ | _⟩ | j
  · refine ⟨e, f * (t e)⁻¹, Or.inr ⟨?_, by rw [inv_mul_cancel_right]; exact a1⟩⟩
    rcases hW _ (conj_mem_vertices hI hp hA h (f * (t e)⁻¹) (hF.vt (vx (Sum.inl (e, true))))) (by
      rw [a2, ← conjugate_inv_conjugate (t e) (X (Sum.inl (e, false))), ← hF.te, ← conjugate_mul₃]; exact conjugate_mono₂ _ (hF.le _)) with c | c
    · refine (hF.ne e ?_).elim
      have c1 := congrArg (cj (t e * f⁻¹)) (c.trans a1)
      rw [← conjugate_mul₃, ← conjugate_mul₃, show t e * f⁻¹ * (f * (t e)⁻¹) = 1 by group, conjugate_one₂, inv_mul_cancel_right] at c1
      exact c1
    · exact e2.trans c.symm
  · refine ⟨e, f, Or.inl ⟨a1, ?_⟩⟩
    rcases hW _ (conj_mem_vertices hI hp hA h (f * t e) (hF.vt (vx (Sum.inl (e, false))))) (by
      rw [a2, hF.te, ← conjugate_mul₃]; exact conjugate_mono₂ _ (hF.le _)) with c | c
    · refine (hF.ne e ?_).elim
      have c1 := congrArg (cj f⁻¹) (c.trans a1)
      rw [conjugate_mul₃, conjugate_inv_conjugate, conjugate_inv_conjugate] at c1
      exact c1.symm
    · exact e2.trans c.symm
  · refine (not_mem_edges_and_cusps₂ hI hp hA h.1 hC ?_).elim
    rw [a2, ← extensionConj_eq_conjSubgroup]
    exact conjExtension_mem_cusps hI hp hA h _ (leg_group_mem_cusps hI hp hA h hF j)

theorem connD_normalizer : IsTreeConnected p vx (fun v : Fin (r + 1) => nz (V v)) t := by
  intro b hb hD ht v0 v1 f0 f1
  have hker : IsClosed (π.ker : Set E) := isClosed_singleton.preimage hA.2.1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hker.isCompact
  obtain ⟨U, hU, hbU⟩ := exists_open_subgroup_invariant_of_isLocallyConstant b hb
  let B : Subgroup π.ker → Prop := fun W => ∀ (v : Fin (r + 1)) (f : π.ker), W = cj f (V v) → b v f = b v0 f0
  have hB : ∀ (v : Fin (r + 1)) (f : π.ker), B (cj f (V v)) ↔ b v f = b v0 f0 := fun v f =>
    ⟨fun c => c v f rfl, fun c w f' e => by
      obtain ⟨rfl, hd⟩ := vertex_eq_and_mem_normalizer_of_conj_eq hI hp hA h hF e
      rw [← c, ← hD v f' _ hd, mul_inv_cancel_left]⟩
  have key := (hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.2.2.2.2.2.2.1 (U ⊓ N) B (hU.inter h.1) inf_le_right
    (fun W hW u hu => by
      obtain ⟨v, ⟨f, rfl⟩, -⟩ := hF.allV W hW
      rw [← conjugate_mul₃, hB, hB, hbU u hu.1])
    (fun C hC V1 h1 V2 h2 l1 l2 => by
      rcases edge_ends_eq_conj_vertices hI hp hA h hF hC h1 h2 l1 l2 with rfl | ⟨e, f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · rw [hB, hB, ht]
      · rw [hB, hB, ht])
  exact ((hB v1 f1).1 ((key _ (conj_mem_vertices hI hp hA h f0 (hF.vt v0)) _ (conj_mem_vertices hI hp hA h f1 (hF.vt v1))).1
    ((hB v0 f0).2 rfl))).symm
end

theorem levelGroupsStatement_holds (p : ℕ) [Fact p.Prime] : LevelGroupsStatement₂ p := by
  intro hI hp Γ E _ _ _ _ _ _ π g n α β x k S N V X t L hA h hF hO
  obtain ⟨hR, hJ, ht, hD⟩ := hO
  have eD : L.D = fun v : Fin (S.r + 1) => nz (V v) := funext fun v => (hD v).1
  have eJ : L.J = fun b : GraphFlag k n => nz (X b) := funext hJ
  unfold Lev.IsGroupData
  rw [eJ, hR, ht, eD]
  refine ⟨isClosed_pResidual₂ p (Subgroup.isClosed_of_isOpen _ h.1), conjNormal_mem_pResidual h, fun v => ?_, fun e => ?_, fun j => ?_,
    connD_normalizer hI hp hA h hF, rigD_normalizer hI hp hA h hF, perm_normalizer hI hp hA h hF⟩
  · have h1 := isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h.1 (Or.inl (hF.vt v))
    exact ⟨isClosed_normalizer_of_isClosed₆ h1.1, h1.2.1.le.trans Subgroup.le_normalizer⟩
  · rw [onto_one_iff_eq_conjugate]
    show nz (X (Sum.inl (e, true))) = _
    rw [hF.te, normaliser_conjugate]
  · obtain ⟨f, hf⟩ := hF.cu j
    refine ⟨f, (onto_one_iff_eq_conjugate _ _ _).2 ?_⟩
    have h1 := ((hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.2.2.1 j f).2
    rw [← hf, eq_top_iff.2 (subgroup_le_normalizer_level h ⊤), top_inf_eq, inf_top_eq] at h1
    show nz (X (Sum.inr j)) = _
    rw [h1, conjugate_sup, procyclic_conj_eq_conjugate, conjSubgroup_eq_self_of_normal f (normal_pResidual_of_normalLevel h)]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
