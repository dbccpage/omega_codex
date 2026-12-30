import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsAssembly.TheoremFromChain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.Main

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Sv Tw cE)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
noncomputable section

theorem as_mod {F : Type} [Group F] {A R N O : Subgroup F} (hR : R.Normal) (h1 : R ≤ O) (h2 : O ≤ N) :
    (N ⊓ (A ⊔ R)) ⊔ O = (A ⊓ N) ⊔ O := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (le_inf inf_le_right (inf_le_left.trans le_sup_left)) _)
  rintro d ⟨d1, d2⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 d2
  exact mul_mem (Subgroup.mem_sup_left ⟨hy, (mul_mem_cancel_right (h2 (h1 hz))).1 d1⟩) (Subgroup.mem_sup_right (h1 hz))

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
  (hI : In p) (hp : p ≠ 2) (hA : LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x)
include hI hp hA

theorem as_can {N N' : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (h' : IsOpenNormalInExtension p π N') (hl : N' ≤ N) {k r : ℕ}
    {vx : GraphFlag k n → Fin (r + 1)} {V : Fin (r + 1) → Subgroup π.ker} {X : GraphFlag k n → Subgroup π.ker} {t : Fin k → π.ker}
    (c : Fam π x N' vx V X t) {D : Fin (r + 1) → Subgroup π.ker} {J : Fin k → Subgroup π.ker}
    (hD : ∀ v : Fin (r + 1), D v ⊔ Op p N' = nz (V v))
    (hJ : ∀ e : Fin k, ∃ d : π.ker, J e ⊔ Op p N' = nz (cj d (X (Sum.inl (e, true))))) :
    (∀ W : Subgroup π.ker, W ∈ LevelVertices π x N ↔ ∃ (v : Fin (r + 1)) (f : π.ker), W = (cj f (D v) ⊓ N) ⊔ Op p N) ∧
    ∀ C : Subgroup π.ker, C ∈ LevelEdges π x N ↔ ∃ (e : Fin k) (f : π.ker), C = (cj f (J e) ⊓ N) ⊔ Op p N := by
  have im : ∀ (A Y : Subgroup π.ker) (f : π.ker), A ⊔ Op p N' = nz Y → (cj f A ⊓ N) ⊔ Op p N = Im p N (cj f Y) :=
    fun A Y f e => by
      rw [Im, normaliser_conjugate, ← e, conjugate_sup, conjSubgroup_eq_self_of_normal f (normal_pResidual_of_normalLevel h'), as_mod (normal_pResidual_of_normalLevel h') (pResidual_mono₂ p hl) (proPResidual_le_self p N)]
  have hc := hI.cmp hp Γ E π g n α β x hA N N' h'.1 hl (le_normalizer_deeperLevel h' N)
  choose d hd using hJ
  refine ⟨fun W => ⟨fun a => ?_, ?_⟩, fun C => ⟨fun a => ?_, ?_⟩⟩
  · obtain ⟨V', b1, rfl⟩ := (hc.2.2.2.2 W a).1
    obtain ⟨v, ⟨f, rfl⟩, -⟩ := c.allV V' b1
    exact ⟨v, f, (im _ _ f (hD v)).symm⟩
  · rintro ⟨v, f, rfl⟩
    rw [im _ _ f (hD v)]
    exact ((levelImage_mem_vertices_and_relIndex_mul_rank hI hp hA h' hl).2 _ (innerConj_mem_vertices hI hp hA h' f (c.vt v))).1
  · obtain ⟨W, w1, -, -, -, w2, -⟩ := (hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.1 C a
    obtain ⟨V', b1, rfl⟩ := (hc.2.2.2.2 W w1).1
    obtain ⟨X', x1, x2, rfl⟩ := exists_flag_over_flag hI hp hA h h' hl b1 (Or.inl a) w2
    obtain ⟨b, ⟨f, -, rfl⟩, -⟩ := c.allF V' b1 X' x1 x2
    rcases b with ⟨e, _ | _⟩ | j
    · refine ⟨e, f * (t e)⁻¹ * (d e)⁻¹, ?_⟩
      rw [im _ _ _ (hd e), conjugate_mul₃, conjugate_inv_conjugate, conjugate_mul₃, c.te, conjugate_inv_conjugate]
    · exact ⟨e, f * (d e)⁻¹, by rw [im _ _ _ (hd e), conjugate_mul₃, conjugate_inv_conjugate]⟩
    · obtain ⟨u, e⟩ := c.cu j
      have b2 : X (Sum.inr j) ∈ LevelTreeComparison.LevelCusps π x N' := e ▸ ((hI.one hp Γ E π g n α β x hA N' h'.1).2.2.2.2.2.2.1 j u).1
      have b3 := conjSubgroup_mem_cusps hI hp hA h' f b2
      rw [extensionConj_eq_conjSubgroup] at b3
      exact (not_mem_edges_and_cusps hI hp hA h.1 a (levelImage_mem_cusps hI hp hA h h' hl b3)).elim
  · rintro ⟨e, f, rfl⟩
    rw [im _ _ f (hd e), ← conjugate_mul₃]
    exact (levelImage_mem_edges_and_le hI hp hA h h' hl (innerConj_mem_vertices hI hp hA h' _ (c.vt _)) (innerConj_mem_edges hI hp hA h' _ (c.ed e true))
      (conjugate_mono₂ _ (c.le _))).1
end

theorem nodalTheoremWithLevels_of_graphOfGroups {p : ℕ} [Fact p.Prime] (hI : In p) (malnormal_quotientKernel : ProfiniteSurfaceGroupLocal.Mal_Cut p) (hCo : ProfiniteSurfaceGroupLocal.TowerChainUnion p) (hTy : TypeTheorem p)
    (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hF : ProfiniteSurfaceGroupLocal.Fr_Cut) (hT : Tree_Cut p) (hM : Match_Cut p) (hC : Count_Cut p) (hX : Exact_Cut p)
    (hP : Pre_Cut) (hE : E1_Cut p) (hV : Vtx_Cut p) (h0 : EdgelessGraphOfGroupsCase p) (h1 : NoNodeLevelHasNoEdge p) : NodalTheoremWithLevels p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA
  have hπ := hA.2.1
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨k, S, L, N, s1, h, h3, n1, n2, l⟩ := exists_levels_of_stabilisers_along_chain hI hp hA malnormal_quotientKernel hF
  obtain ⟨D, y, t, hy, hl⟩ := ChainLimit.lm_ex hπ (fun i => (h i).1) fun i => (h i).2.2
  choose K i1 i2 ac hK using ChainLimit.lm_fld hCo hπ (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2) h3 hy hl
    (ChainLimit.noInclusions_of_chainLimit hπ (fun i => (h i).1) (fun i => (h i).2.2) h3 hl)
  obtain ⟨y', hy', t', a, a', z, nod, hd⟩ := as_core hTy hCur hF hT hM hC hX hP hE hV hA s1
    (@Lev.mk p _ Γ E _ π k n S ⊥ D y hy t K i1 i2 ac) rfl
    (ChainLimit.isGraphOfGroups_of_chainLimit hπ (fun i => (h i).1) (fun i => (h i).2.2) h3 _ rfl hl) hK
  have can : Can p π x (S.gr D y' hy' t' a a' z) := fun U hU => by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, N i ≤ U := by
      by_contra hn
      obtain ⟨f, hf⟩ := ChainLimit.lm_pt (fun i : ℕ => (N i : Set π.ker) ∩ (U : Set π.ker)ᶜ)
        (fun i => (Subgroup.isClosed_of_isOpen _ (n1 i).1.1).inter hU.1.isClosed_compl)
        (fun i => Set.inter_subset_inter_left _ (n1 i).2) fun i => by
          obtain ⟨f, f1, f2⟩ := SetLike.not_le_iff_exists.1 (not_exists.1 hn i)
          exact ⟨f, f1, f2⟩
      exact (hf 0).2 (n2 f (fun i => (hf i).1) ▸ U.one_mem)
    obtain ⟨V, X, t0, c, o⟩ := l i
    refine as_can hI hp hA hU (n1 i).1 hi c (D := D) (J := fun e => Cyc (y' (Sum.inl (e, true))))
      (fun v => by rw [← o.1, hl.2.1, (o.2.2.2 v).1]) fun e => ?_
    obtain ⟨d, hd⟩ := hd (Sum.inl (e, true))
    refine ⟨d, ?_⟩
    rw [normaliser_conjugate, ← o.2.1, ← hl.2.2.1, o.1, conjugate_sup, conjSubgroup_eq_self_of_normal d (normal_pResidual_of_normalLevel (n1 i).1)]
    exact congrArg (· ⊔ Op p (N i)) ((onto_one_iff_eq_conjugate _ _ _).1 hd)
  refine ⟨k, _, nod, can, fun e => ?_, fun ns => ?_⟩
  · subst e
    exact (h0 hp Γ E π g n α β x _ hA nod).2
  · obtain ⟨U, -, u1, u2⟩ := ns ⊤ isOpen_univ
    by_contra hk
    have := ((can U u1).2 _).2 ⟨⟨0, Nat.pos_of_ne_zero hk⟩, 1, rfl⟩
    rw [h1 hI.lvl hp Γ E π g n α β x U hA u1 u2] at this
    exact this

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
