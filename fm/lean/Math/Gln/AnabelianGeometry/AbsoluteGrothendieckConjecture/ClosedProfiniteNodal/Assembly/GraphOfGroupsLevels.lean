import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Assembly.NodalFromChain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.LevelChain.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsAssembly.GraphOfGroupsLevels

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension IsQuotE)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank Sv cE)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw HasFiniteProcyclicOrbit)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
  (hI : In p) (hp : p ≠ 2) (hA : HasCofinalNodeLevels p π α β x)
include hI hp hA

theorem mem_vertices_iff_and_mem_edges_iff_conj_inf_sup {N N' : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (h' : IsOpenNormalInExtension p π N') (hl : N' ≤ N) {k r : ℕ}
    {vx : GraphFlag k n → Fin (r + 1)} {V : Fin (r + 1) → Subgroup π.ker} {X : GraphFlag k n → Subgroup π.ker} {t : Fin k → π.ker}
    (c : Fam π x N' vx V X t) {D : Fin (r + 1) → Subgroup π.ker} {J : Fin k → Subgroup π.ker}
    (hD : ∀ v : Fin (r + 1), D v ⊔ Op p N' = nz (V v))
    (hJ : ∀ e : Fin k, ∃ d : π.ker, J e ⊔ Op p N' = nz (cj d (X (Sum.inl (e, true))))) :
    (∀ W : Subgroup π.ker, W ∈ LevelVertices₂ π x N ↔ ∃ (v : Fin (r + 1)) (f : π.ker), W = (cj f (D v) ⊓ N) ⊔ Op p N) ∧
    ∀ C : Subgroup π.ker, C ∈ LevelEdges₂ π x N ↔ ∃ (e : Fin k) (f : π.ker), C = (cj f (J e) ⊓ N) ⊔ Op p N := by
  have im : ∀ (A Y : Subgroup π.ker) (f : π.ker), A ⊔ Op p N' = nz Y → (cj f A ⊓ N) ⊔ Op p N = Im p N (cj f Y) :=
    fun A Y f e => by
      rw [Im, normaliser_conjugate, ← e, conjugate_sup, conjSubgroup_eq_self_of_normal f (normal_pResidual_of_normalLevel h'), as_mod (normal_pResidual_of_normalLevel h') (pResidual_mono₂ p hl) (proPResidual_le_self p N)]
  have hc := hI.cmp hp Γ E π g n α β x hA N N' h'.1 hl (subgroup_le_normalizer_level h' N)
  choose d hd using hJ
  refine ⟨fun W => ⟨fun a => ?_, ?_⟩, fun C => ⟨fun a => ?_, ?_⟩⟩
  · obtain ⟨V', b1, rfl⟩ := (hc.2.2.2.2 W a).1
    obtain ⟨v, ⟨f, rfl⟩, -⟩ := c.allV V' b1
    exact ⟨v, f, (im _ _ f (hD v)).symm⟩
  · rintro ⟨v, f, rfl⟩
    rw [im _ _ f (hD v)]
    exact ((image_mem_vertices_and_relIndex_mul_rank hI hp hA h' hl).2 _ (conj_mem_vertices hI hp hA h' f (c.vt v))).1
  · obtain ⟨W, w1, -, -, -, w2, -⟩ := (hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.1 C a
    obtain ⟨V', b1, rfl⟩ := (hc.2.2.2.2 W w1).1
    obtain ⟨X', x1, x2, rfl⟩ := exists_flag_over_flag₂ hI hp hA h h' hl b1 (Or.inl a) w2
    obtain ⟨b, ⟨f, -, rfl⟩, -⟩ := c.allF V' b1 X' x1 x2
    rcases b with ⟨e, _ | _⟩ | j
    · refine ⟨e, f * (t e)⁻¹ * (d e)⁻¹, ?_⟩
      rw [im _ _ _ (hd e), conjugate_mul₃, conjugate_inv_conjugate, conjugate_mul₃, c.te, conjugate_inv_conjugate]
    · exact ⟨e, f * (d e)⁻¹, by rw [im _ _ _ (hd e), conjugate_mul₃, conjugate_inv_conjugate]⟩
    · obtain ⟨u, e⟩ := c.cu j
      have b2 : X (Sum.inr j) ∈ LevelCusps₂ π x N' := e ▸ ((hI.one hp Γ E π g n α β x hA N' h'.1).2.2.2.2.2.2.1 j u).1
      have b3 := conjExtension_mem_cusps hI hp hA h' f b2
      rw [extensionConj_eq_conjSubgroup] at b3
      exact (not_mem_edges_and_cusps₂ hI hp hA h.1 a (image_mem_cusps hI hp hA h h' hl b3)).elim
  · rintro ⟨e, f, rfl⟩
    rw [im _ _ f (hd e), ← conjugate_mul₃]
    exact (image_mem_edges_and_le hI hp hA h h' hl (conj_mem_vertices hI hp hA h' _ (c.vt _)) (conj_mem_edges hI hp hA h' _ (c.ed e true))
      (conjugate_mono₂ _ (c.le _))).1
end

theorem closedNodalTheoremCofinalNodes_of_intermediate {p : ℕ} [Fact p.Prime] (hI : In p) (hCo : ProfiniteSurfaceGroupLocal.TowerChainUnion p) (hTy : TypeTheorem p)
    (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hM : Mat_Cut p) (hRe : Rem_Cut) (hK0 : Mrk_Cut p) (hU0 : Uni_Cut p)
    (hP : ClosedProfiniteNodalTheorem.Pre_Cut) (hE : E1_Cut p) (hV : Vtx_Cut p) : ClosedNodalTheoremCofinalNodes p := by
  intro hp Γ E _ _ _ _ _ _ π g α β h0 hc
  have hA : HasCofinalNodeLevels p π α β (nl π.ker) := ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
    ⟨h0.2.2.2.2.2.2.1, hc⟩, h0.2.2.2.2.2.2.2⟩
  have hπ := hA.2.1
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨k, S, L, N, s1, h, h3, n1, n2, l⟩ := exists_chain_isLevelOfNodalData hI hp hA
  have hk : 0 < k := by
    obtain ⟨V, X, t0, c, -⟩ := l 0
    obtain ⟨C, hC⟩ := hI.edge₄ hp Γ E π g 0 α β _ hA (N 0) (n1 0).1.1
    obtain ⟨W, w1, -, -, -, w2, -⟩ := (hI.one hp Γ E π g 0 α β _ hA (N 0) (n1 0).1.1).2.2.2.2.1 C hC
    obtain ⟨⟨e, _⟩ | j, -⟩ := c.allF W w1 C (Or.inl hC) w2
    exacts [e.pos, j.elim0]
  obtain ⟨D, y, t, hy, hl⟩ := ChainLimit.lm_ex hπ (fun i => (h i).1) fun i => (h i).2.2
  choose K i1 i2 ac hK using ChainLimit.lm_fld hCo hπ (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2) h3 hy hl
    (ChainLimit.noInclusions_of_chainLimit hπ (fun i => (h i).1) (fun i => (h i).2.2) h3 hl)
  obtain ⟨y', hy', t', a, a', z, nod, hd⟩ := as_core0 hTy hCur hM hRe hK0 hU0 hP hE hV hp hA hk s1
    (@Lev.mk p _ Γ E _ π k 0 S ⊥ D y hy t K i1 i2 ac) rfl
    (ChainLimit.isGraphOfGroups_of_chainLimit hπ (fun i => (h i).1) (fun i => (h i).2.2) h3 _ rfl hl) hK
  have can : ClosedProfiniteNodalTheorem.Can p π (nl π.ker) (S.gr D y' hy' t' a a' z) := fun U hU => by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, N i ≤ U := by
      by_contra hn
      obtain ⟨f, hf⟩ := ChainLimit.lm_pt (fun i : ℕ => (N i : Set π.ker) ∩ (U : Set π.ker)ᶜ)
        (fun i => (Subgroup.isClosed_of_isOpen _ (n1 i).1.1).inter hU.1.isClosed_compl)
        (fun i => Set.inter_subset_inter_left _ (n1 i).2) fun i => by
          obtain ⟨f, f1, f2⟩ := SetLike.not_le_iff_exists.1 (not_exists.1 hn i)
          exact ⟨f, f1, f2⟩
      exact (hf 0).2 (n2 f (fun i => (hf i).1) ▸ U.one_mem)
    obtain ⟨V, X, t0, c, o⟩ := l i
    refine mem_vertices_iff_and_mem_edges_iff_conj_inf_sup hI hp hA hU (n1 i).1 hi c (D := D) (J := fun e => Cyc (y' (Sum.inl (e, true))))
      (fun v => by rw [← o.1, hl.2.1, (o.2.2.2 v).1]) fun e => ?_
    obtain ⟨d, hd⟩ := hd (Sum.inl (e, true))
    refine ⟨d, ?_⟩
    rw [normaliser_conjugate, ← o.2.1, ← hl.2.2.1, o.1, conjugate_sup, conjSubgroup_eq_self_of_normal d (normal_pResidual_of_normalLevel (n1 i).1)]
    exact congrArg (· ⊔ Op p (N i)) ((onto_one_iff_eq_conjugate _ _ _).1 hd)
  exact ⟨k, _, ⟨hk, nod⟩, can⟩

theorem closedNodalTheoremWithLevels_of_cofinalNodes {p : ℕ} [Fact p.Prime] (hB : ClosedGroupLevels.InertiaActionStatement₂ p) (h : ClosedNodalTheoremCofinalNodes p) : ClosedNodalTheoremWithLevels p := by
  intro hp Γ E _ _ _ _ _ _ π g α β ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7, a8⟩
  obtain ⟨b1, b2⟩ := hB hp Γ E π g α β _ a1 a2 a3 a4 a5 a6 a7 a8
  exact h hp Γ E π g α β b1 b2

theorem closedNodalTheorem_of_withLevels {p : ℕ} [Fact p.Prime] (h : ClosedNodalTheoremWithLevels p) : ClosedNodalTheorem p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hA
  obtain ⟨k, G, h1, -⟩ := h hp Γ E π g α β hA
  exact ⟨k, G, h1⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
