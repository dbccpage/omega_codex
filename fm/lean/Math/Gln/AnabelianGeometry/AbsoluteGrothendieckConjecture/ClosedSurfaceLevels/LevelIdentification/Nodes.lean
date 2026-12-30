import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.Nodes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.StabiliserImageGraph

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd
end AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}
variable {L : Lv x N} {k k' : ℕ} {G : CuspidalGraphOfGroups L.F1 k L.n1} {A : Fin (G.r + 1) → Subgroup π.ker}
  {X : GraphFlag k L.n1 → Subgroup π.ker} {G' : CuspidalGraphOfGroups L.F1 k' L.n1} {φ : Fin (G'.r + 1) → Fin (G.r + 1)}
namespace Bd
variable (h : Bd π N' L G A X G' φ)
include h

theorem flag_conj_edge_or_cusp (b' : GraphFlag k' L.n1) :
    (∃ e : Fin k', ConjCyc (G'.c e) (G'.y b')) ∨ ∃ j : Fin L.n1, ConjCyc (L.y j) (G'.y b') := by
  rcases b' with ⟨e, _ | _⟩ | j
  · exact Or.inl ⟨e, id_cc_symm (id_cc.2 ⟨_, id_rel (h.good.1.2.1 e)⟩)⟩
  · exact Or.inl ⟨e, id_cc.2 ⟨1, (cj_one_left _).symm⟩⟩
  · exact Or.inr ⟨j, h.good.1.2.2 j⟩
theorem id_key [CompactSpace π.ker] [T2Space E] (hp : p ≠ 2) (hF : Fix_Cut p)
    (hN : ∀ V' : Subgroup π.ker, HasNontrivialFlagStabiliser π x N N' V' →
      ∀ D : Subgroup L.F1, D = ((N ⊓ nz V').subgroupOf N).map L.q → ∀ c : D, MaxCyc c →
        (∀ Y ∈ LevelFlags₂ π x N', Y ≤ V' → ¬ L.pre (Cyc (c : L.F1)) ≤ Im p N Y) →
        ¬ ∃ S : Finset D, ∀ e ∈ ExtensionNormaliser π N ⊓ Sv π N' V', ∀ u u' : N, L.q u = c →
          (u' : π.ker) = MulAut.conjNormal e (u : π.ker) →
            ∃ s ∈ S, ∃ d : D, Cyc (L.q u') = Cyc ((d * s * d⁻¹ : D) : L.F1))
    {w : Fin (G'.r + 1)} {c : L.F1} (hc : c ∈ G'.D w) (hm : MaxCyc c) (hn : c ∉ Cusp L.y) (hf : HasFiniteNormaliserOrbit π L.q c) :
    ∃ e : Fin k', ConjCyc (G'.c e) c := by
  classical
  have hU := h.is.2.1
  by_cases h1 : ∃ Y ∈ LevelFlags₂ π x N', L.pre (Cyc c) ≤ Im p N Y
  · obtain ⟨Y, hY, hle⟩ := h1
    obtain ⟨f, b', e⟩ := h.id_down hY fun h0 =>
      (id_pre_ne L hU).2 hm.1 (le_antisymm (h0 ▸ hle) (proPResidual_le_levelPreimage L hU _))
    rw [e, levelPreimage_le_iff L hU.2.1, conjSubgroup_cyc] at hle
    have e2 : ConjCyc (G'.y b') c := ⟨f, le_antisymm hle (hm.2 _ hle)⟩
    rcases h.flag_conj_edge_or_cusp b' with ⟨e, he⟩ | ⟨j, hj⟩
    · exact ⟨e, id_cc_trans he e2⟩
    · exact absurd (id_cusp_cc (id_cc_trans hj e2)) hn
  have hcl := (h.good.1.1 w).1
  refine absurd ?_ (hN (A (φ w)) (h.rp.1 _) (G'.D w) ((h.eD w).trans (h.hD _).1) ⟨c, hc⟩
    ⟨fun h0 => hm.1 (congrArg Subtype.val h0), fun c' h0 => (id_sub_le hcl).2 (hm.2 _ ((id_sub_le hcl).1 h0))⟩
    fun Y hY _ hle => h1 ⟨Y, hY, hle⟩)
  obtain ⟨S, hS⟩ := hf
  let s' : L.F1 → G'.D w := fun s => if h : ∃ a : G'.D w, ConjCyc s a then h.choose else 1
  refine ⟨S.image s', fun e he u u' e1 e2 => ?_⟩
  obtain ⟨s, hs, s1⟩ := hS e he.1 u u' e1 e2
  have e3 := preimage_procyclic_conjNormal L h.is he.1 e2
  have hD : L.pre (G'.D w) = Im p N (A (φ w)) := by rw [h.eD, (h.hD _).2]
  have hle : Cyc (L.q u') ≤ G'.D w := by
    rw [← levelPreimage_le_iff L hU.2.1, e3, hD, ← (mem_extNormaliser_iff_conj_eq π).1 he.2.2, stabiliserImage_extConj he.1, cE_le_cE_iff, ← hD, e1]
    exact levelPreimage_mono L (procyclic_le_of_isClosed₄ hcl hc)
  have ex : ∃ a : G'.D w, ConjCyc s a := ⟨⟨_, hle (self_mem_procyclic _)⟩, s1⟩
  have s2 : ConjCyc s (s' s : L.F1) := by simp only [s', dif_pos ex]; exact ex.choose_spec
  obtain ⟨t, ht⟩ := id_cc.1 (id_cc_trans (id_cc_symm s2) s1)
  refine ⟨s' s, Finset.mem_image_of_mem _ hs, ?_⟩
  rcases hF hp L.F1 L.g1 L.n1 L.α1 L.β1 L.y k' G' h.is.2.2.1 h.is.2.2.2.2.2.1 h.good _ w w t (id_closed (L.q u')) hle
    (ht ▸ cj_le_cj_iff.2 (procyclic_le_of_isClosed₄ hcl (s' s).2)) with ⟨-, h2⟩ | ⟨e', r, h2⟩
  · exact ⟨⟨t, h2⟩, ht.trans (conjSubgroup_cyc _ _)⟩
  · obtain ⟨Y, hY, e4⟩ := h.id_up r (Sum.inl (e', true))
    refine absurd ⟨_, h.c.id_cFg (inv_mem he.2.1) hY, ?_⟩ h1
    rw [stabiliserImage_extConj (inv_mem he.1), ← e4, ← cE_le_cE_iff π (e := e), cE_cE_inv, conjSubgroup_cyc]
    exact (e1 ▸ e3).symm.le.trans (levelPreimage_mono L h2)
theorem id_nodes [CompactSpace E] [CompactSpace π.ker] [T2Space E] (hp : p ≠ 2) (hF : Fix_Cut p) (hE : FewerEdgesLargerVertexGroups₂ p)
    (o1 : IsOpen (ExtensionNormaliser π N : Set E)) (o2 : IsOpen (ExtensionNormaliser π N' : Set E))
    (hN : ∀ V' : Subgroup π.ker, HasNontrivialFlagStabiliser π x N N' V' →
      ∀ D : Subgroup L.F1, D = ((N ⊓ nz V').subgroupOf N).map L.q → ∀ c : D, MaxCyc c →
        (∀ Y ∈ LevelFlags₂ π x N', Y ≤ V' → ¬ L.pre (Cyc (c : L.F1)) ≤ Im p N Y) →
        ¬ ∃ S : Finset D, ∀ e ∈ ExtensionNormaliser π N ⊓ Sv π N' V', ∀ u u' : N, L.q u = c →
          (u' : π.ker) = MulAut.conjNormal e (u : π.ker) →
            ∃ s ∈ S, ∃ d : D, Cyc (L.q u') = Cyc ((d * s * d⁻¹ : D) : L.F1)) :
    LIs π ({ L with k := k', G := G' } : Lv x N) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, a9⟩ := h.is
  have ed : ∀ e' : Fin k', ∃ e : Fin L.k, ConjCyc (L.G.c e) (G'.c e') := fun e' => by
    obtain ⟨m1, m2⟩ := h.good.2.1.1 e'
    obtain ⟨Y, hY, e⟩ := h.id_up 1 (Sum.inl (e', true))
    rw [cj_one_left] at e
    exact (a9 _ m1 m2).1 (h.id_fin o1 o2 hY m1.1 e)
  refine ⟨a1, a2, a3, a4, a5, a6, h.good, h.rig, fun z z1 z2 => (a9 z z1 z2).trans ⟨?_, ?_⟩⟩
  · rintro ⟨e, he⟩
    obtain ⟨w, f, hw⟩ := hE hp L.F1 L.g1 L.n1 L.α1 L.β1 L.y L.k k' L.G G' a3 a6 a7 h.good ed (L.G.vt e)
    have c1 : ConjCyc (L.G.c e) (f⁻¹ * L.G.c e * f) := ⟨f⁻¹, by rw [inv_inv]⟩
    have c2 := id_cc_trans (id_cc_symm he) c1
    have m1 := id_max_cc c2 z1
    have m2 : f⁻¹ * L.G.c e * f ∉ Cusp L.y := fun h0 => z2 (id_cusp_inv (id_cc_symm c2) h0)
    obtain ⟨e', he'⟩ := h.id_key hp hF hN (mem_cj_iff.1 (hw (L.G.hy _))) m1 m2 ((a9 _ m1 m2).2 ⟨e, c1⟩)
    exact ⟨e', id_cc_trans he' (id_cc_symm c2)⟩
  · rintro ⟨e', he'⟩
    obtain ⟨e, he⟩ := ed e'
    exact ⟨e, id_cc_trans he he'⟩
end Bd
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
