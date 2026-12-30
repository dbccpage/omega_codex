import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.ImageGraphContraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.LocalFlags

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Id (stabiliserImage_extConj stabiliserImage_extConj_ne_proPResidual id_cusp_cc id_cusp_inv id_max_cc)
end AbsoluteGrothendieck.ClosedGroupLevels.Id
namespace AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd
end AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
end
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem preimage_procyclic_conjNormal [CompactSpace π.ker] [T2Space E] (L : Lv x N) (hL : LIs π L) {e : E} (he : e ∈ ExtensionNormaliser π N) {u u' : N}
    (h : (u' : π.ker) = MulAut.conjNormal e (u : π.ker)) : L.pre (Cyc (L.q u')) = cE π e (L.pre (Cyc (L.q u))) := by
  rw [id_pre_cyc L hL.2.1 hL.1, id_pre_cyc L hL.2.1 hL.1, cE_sup_distrib, cE_Op_comm, (mem_extNormaliser_iff_conj_eq π).1 he, h]
  congr 1
  exact (procyclic_map_of_continuous (MulAut.conjNormal e : MulAut π.ker).toMonoidHom (continuous_conjNormal_ker₂ π e) _).symm
variable (π N') in
structure Bd (L : Lv x N) {k k' : ℕ} (G : CuspidalGraphOfGroups L.F1 k L.n1) (A : Fin (G.r + 1) → Subgroup π.ker)
    (X : GraphFlag k L.n1 → Subgroup π.ker) (G' : CuspidalGraphOfGroups L.F1 k' L.n1) (φ : Fin (G'.r + 1) → Fin (G.r + 1)) : Prop where
  c : Cx π x N N'
  is : LIs π L
  str : IsStructureWithBivalentVertices p G L.y
  rp : IsConjugacyRepresentatives {V' : Subgroup π.ker | HasNontrivialFlagStabiliser π x N N' V'} N A
  hD : ∀ v : Fin (G.r + 1), G.D v = ((N ⊓ nz (A v)).subgroupOf N).map L.q ∧ L.pre (G.D v) = Im p N (A v)
  fl : ∀ b : GraphFlag k L.n1, X b ∈ LevelFlags₂ π x N' ∧ X b ≤ A (G.vx b) ∧ G.y b ≠ 1 ∧ L.pre (Cyc (G.y b)) = Im p N (X b)
  un : ∀ (v : Fin (G.r + 1)), ∀ Y ∈ LevelFlags₂ π x N', Y ≤ A v → Im p N Y ≠ Op p N →
    ∃! b : GraphFlag k L.n1, G.vx b = v ∧ ∃ s ∈ N ⊓ nz (A v), Y = cj s (X b)
  good : G'.Good p L.y L.g1
  rig : G'.Rig
  eD : ∀ v : Fin (G'.r + 1), G'.D v = G.D (φ v)
  big : ∀ w : Fin (G.r + 1), Big p G w ↔ ∃ v : Fin (G'.r + 1), φ v = w
  g6 : ∀ b' : GraphFlag k' L.n1, ∃ b : GraphFlag k L.n1, G.vx b = φ (G'.vx b') ∧
    ∃ d ∈ G'.D (G'.vx b'), Cyc (G'.y b') = Cyc (d * G.y b * d⁻¹)
  g7 : ∀ b : GraphFlag k L.n1, ∃ b' : GraphFlag k' L.n1, ConjCyc (G'.y b') (G.y b)
variable {L : Lv x N} {k k' : ℕ} {G : CuspidalGraphOfGroups L.F1 k L.n1} {A : Fin (G.r + 1) → Subgroup π.ker}
  {X : GraphFlag k L.n1 → Subgroup π.ker} {G' : CuspidalGraphOfGroups L.F1 k' L.n1} {φ : Fin (G'.r + 1) → Fin (G.r + 1)}
namespace Bd
variable (h : Bd π N' L G A X G' φ)
include h
theorem exists_eq_conj_flag_of_image_ne {Y : Subgroup π.ker} (hY : Y ∈ LevelFlags₂ π x N') (hi : Im p N Y ≠ Op p N) :
    ∃ m ∈ N, ∃ b : GraphFlag k L.n1, Y = cj m (X b) := by
  obtain ⟨V, v1, v2⟩ := h.c.exists_levelVertex_ge_of_mem_levelFlags hY
  obtain ⟨v, ⟨u, hu, rfl⟩, -⟩ := h.rp.2 V ⟨v1, Y, hY, v2, hi⟩
  obtain ⟨b, ⟨-, s, hs, e⟩, -⟩ := h.un v (cj u⁻¹ Y) (h.c.conj_mem_levelFlags_of_pair (inv_mem hu) hY)
    (by rw [← cj_le_cj_iff (f := u), cj_cj_inv₂]; exact v2) (id_Im_ne (inv_mem hu) hi)
  exact ⟨u * s, N.mul_mem hu hs.1, b, by rw [cj_mul_left, ← e, cj_cj_inv₂]⟩
theorem preimage_conj_flag_eq_image (u : N) (b : GraphFlag k L.n1) : L.pre (cj (L.q u) (Cyc (G.y b))) = Im p N (cj (u : π.ker) (X b)) := by
  rw [pre_cj_q_eq_cj_pre, (h.fl b).2.2.2, stabiliserImage_conj u.2]
theorem id_up (f : L.F1) (b' : GraphFlag k' L.n1) : ∃ Y ∈ LevelFlags₂ π x N', L.pre (cj f (Cyc (G'.y b'))) = Im p N Y := by
  obtain ⟨b, -, d, -, e⟩ := h.g6 b'
  obtain ⟨u, hu⟩ := h.is.2.1.2.1 (f * d)
  exact ⟨_, h.c.conj_mem_levelFlags_of_pair u.2 (h.fl b).1, by rw [e, ← conjSubgroup_cyc, ← cj_mul_left, ← hu, h.preimage_conj_flag_eq_image]⟩
theorem id_down {Y : Subgroup π.ker} (hY : Y ∈ LevelFlags₂ π x N') (hi : Im p N Y ≠ Op p N) :
    ∃ (f : L.F1) (b' : GraphFlag k' L.n1), Im p N Y = L.pre (cj f (Cyc (G'.y b'))) := by
  obtain ⟨m, hm, b, rfl⟩ := h.exists_eq_conj_flag_of_image_ne hY hi
  obtain ⟨b', e⟩ := h.g7 b
  obtain ⟨t, e⟩ := id_cc.1 e
  exact ⟨L.q ⟨m, hm⟩ * t, b', by rw [cj_mul_left, ← e, h.preimage_conj_flag_eq_image]⟩
theorem id_fin [CompactSpace E] [CompactSpace π.ker] [T2Space E] (o1 : IsOpen (ExtensionNormaliser π N : Set E))
    (o2 : IsOpen (ExtensionNormaliser π N' : Set E)) {Y : Subgroup π.ker} (hY : Y ∈ LevelFlags₂ π x N') {z : L.F1} (hz : z ≠ 1)
    (e0 : L.pre (Cyc z) = Im p N Y) : HasFiniteNormaliserOrbit π L.q z := by
  classical
  have hU := h.is.2.1
  have : Finite (E ⧸ (ExtensionNormaliser π N ⊓ ExtensionNormaliser π N')) := Subgroup.quotient_finite_of_isOpen _ (o1.inter o2)
  have := Fintype.ofFinite (E ⧸ (ExtensionNormaliser π N ⊓ ExtensionNormaliser π N'))
  choose ub hub using fun b : GraphFlag k L.n1 => hU.2.1 (G.y b)
  let s : (E ⧸ (ExtensionNormaliser π N ⊓ ExtensionNormaliser π N')) × GraphFlag k L.n1 → L.F1 := fun a =>
    if h : MulAut.conjNormal a.1.out (ub a.2 : π.ker) ∈ N then L.q ⟨_, h⟩ else 1
  refine ⟨Finset.univ.image s, fun e he u u' h1 h2 => ?_⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (ExtensionNormaliser π N ⊓ ExtensionNormaliser π N') e
  have hi : Im p N Y ≠ Op p N := e0 ▸ (id_pre_ne L hU).2 hz
  obtain ⟨m, hm, b, e1⟩ := h.exists_eq_conj_flag_of_image_ne (h.c.id_cFg (inv_mem a.2.2) hY) (stabiliserImage_extConj_ne_proPResidual (inv_mem a.2.1) hi)
  have he2 : e * a ∈ ExtensionNormaliser π N := mul_mem he a.2.1
  have mem : ∀ w ∈ N, MulAut.conjNormal (e * a) w ∈ N := fun w hw =>
    ((mem_extNormaliser_iff_conj_eq π).1 he2).le ((conjNormal_mem_cE_iff π _).2 hw)
  refine ⟨s (QuotientGroup.mk e, b), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    id_cc.2 ⟨L.q ⟨_, mem m hm⟩, (levelPreimage_inj L hU.2.1).1 ?_⟩⟩
  have e2 : s (QuotientGroup.mk e, b) = L.q ⟨_, mem _ (ub b).2⟩ := by
    simp only [s, ha]; exact dif_pos (mem _ (ub b).2)
  rw [pre_cj_q_eq_cj_pre, e2, preimage_procyclic_conjNormal L h.is he h2, preimage_procyclic_conjNormal L h.is he2 (u := ub b) (u' := ⟨_, mem _ (ub b).2⟩) rfl, h1, e0, hub, (h.fl b).2.2.2,
    ← cE_cj_eq_cj_conjNormal, ← stabiliserImage_conj hm, ← e1, stabiliserImage_extConj (inv_mem a.2.1), ← cE_mul_left, mul_inv_cancel_right]
end Bd
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
