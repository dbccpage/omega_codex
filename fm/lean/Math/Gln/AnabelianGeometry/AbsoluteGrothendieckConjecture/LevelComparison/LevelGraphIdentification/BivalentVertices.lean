import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.ImageGraphContraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.CuspClassExponent

namespace AbsoluteGrothendieck.LevelTreeComparison.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
theorem id_rig {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}
    (hr : G.Rig) (ht : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    {b : GraphFlag k n} (hb : Cyc (G.y b) ≠ ⊥) {w : Fin (G.r + 1)} {f : F} (h : Cyc (G.y b) ≤ cj f (G.D w)) :
    ∃ b2 : GraphFlag k n, G.vx b2 = w ∧ ∃ d ∈ G.D w, Cyc (G.y b) = cj (f * d) (Cyc (G.y b2)) := by
  have key : ∀ (e : Fin k) (f : F), Cyc (G.c e) ≠ ⊥ → Cyc (G.c e) ≤ cj f (G.D w) →
      ∃ b2 : GraphFlag k n, G.vx b2 = w ∧ ∃ d ∈ G.D w, Cyc (G.c e) = cj (f * d) (Cyc (G.y b2)) := fun e f hb h => by
    rcases hr.2.1 e w f _ (mt id_cyc_bot.2 hb) (self_mem_procyclic _) (mem_cj_iff.1 (h (self_mem_procyclic _))) with ⟨a, c⟩ | ⟨a, c⟩
    · exact ⟨_, a.symm, f⁻¹, inv_mem c, by rw [mul_inv_cancel, cj_one_left]; rfl⟩
    · exact ⟨_, a.symm, _, inv_mem c, (id_rel (ht e)).trans (by congr 1; group)⟩
  rcases b with ⟨e, _ | _⟩ | j
  · have e1 : Cyc (G.c e) = cj (G.t e) (Cyc (G.y (Sum.inl (e, false)))) := id_rel (ht e)
    obtain ⟨b2, a, d, hd, e2⟩ := key e (G.t e * f) (fun h0 => hb (by
      rw [← cj_eq_cj_iff (f := G.t e), ← e1, h0]; exact (Subgroup.map_bot _).symm)) (by rw [e1, cj_mul_left, cj_le_cj_iff]; exact h)
    exact ⟨b2, a, d, hd, by rw [← cj_eq_cj_iff (f := G.t e), ← e1, e2, mul_assoc, cj_mul_left]⟩
  · exact key e f hb h
  · obtain ⟨a, c⟩ := hr.2.2.2 j w f _ (mt id_cyc_bot.2 hb) (self_mem_procyclic _) (mem_cj_iff.1 (h (self_mem_procyclic _)))
    exact ⟨_, a.symm, f⁻¹, inv_mem c, by rw [mul_inv_cancel, cj_one_left]⟩
theorem id_big_inj {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {k n : ℕ} {G : CuspidalGraphOfGroups F k n}
    {v : Fin (G.r + 1)} (hc : IsClosed (G.D v : Set F)) (hB : Big p G v) {b1 b2 : GraphFlag k n} (h1 : G.vx b1 = v)
    (h2 : G.vx b2 = v) {d1 d2 : F} (m1 : d1 ∈ G.D v) (m2 : d2 ∈ G.D v)
    (h : cj d1 (Cyc (G.y b1)) = cj d2 (Cyc (G.y b2))) : b1 = b2 := by
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hc.isCompact
  obtain ⟨e1, n1, c1⟩ := hB.2 ((G.ev v).symm ⟨b1, h1⟩)
  obtain ⟨e2, n2, c2⟩ := hB.2 ((G.ev v).symm ⟨b2, h2⟩)
  rw [Equiv.apply_symm_apply, ← conjSubgroup_cyc] at c1 c2
  by_contra ne
  refine (cuspDifferenceLowersWeight_holds₂ p hp (G.D v) _ _ _ _ _ (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP _) hB.1).2.1 ((G.ev v).symm ⟨b1, h1⟩)
    ((G.ev v).symm ⟨b2, h2⟩) (fun h0 => ne (congrArg Subtype.val ((G.ev v).symm.injective h0)))
    ⟨⟨e2, n2⟩ * ⟨d2, m2⟩⁻¹ * ⟨d1, m1⟩ * ⟨e1, n1⟩⁻¹, (id_sub_eq hc).2 ?_⟩
  refine Eq.trans ?_ (conjSubgroup_cyc (e2 * d2⁻¹ * d1 * e1⁻¹) _)
  rw [c1, c2, cj_mul_left, cj_inv_cj₂, cj_mul_left, h, cj_mul_left, cj_inv_cj₂]
theorem id_mid {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}
    {v : Fin (G.r + 1)} (h : Mid G v) : ∃ b1 b2 : GraphFlag k n, b1 ≠ b2 ∧ G.vx b1 = v ∧ G.vx b2 = v ∧
      ∀ b : GraphFlag k n, G.vx b = v → b = b1 ∨ b = b2 := by
  let e : Fin 2 ≃ {b : GraphFlag k n // G.vx b = v} := (finCongr h.2.1.symm).trans (G.ev v)
  refine ⟨e 0, e 1, fun h0 => absurd (e.injective (Subtype.ext h0)) (by decide), (e 0).2, (e 1).2, fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
  fin_cases i
  · exact Or.inl (congrArg Subtype.val hi).symm
  · exact Or.inr (congrArg Subtype.val hi).symm
theorem id_stab {F : Type} [Group F] {N Z : Subgroup F} {m s : F} (hm : m ∈ N) (hs : s ∈ N ⊓ nz Z) :
    m * s * m⁻¹ ∈ N ⊓ nz (cj m Z) :=
  ⟨N.mul_mem (N.mul_mem hm hs.1) (N.inv_mem hm), cj_nz_comm m Z ▸ mul_mul_inv_mem_conjSubgroup m hs.2⟩
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem Cx.id_U (c : Cx π x N N') {Y V : Subgroup π.ker} (hY : Y ∈ LevelFlags π x N') (hV : V ∈ LevelVertices π x N') (hle : Y ≤ V)
    (hi : Im p N Y ≠ Op p N) {s : π.ker} (h1 : s ∈ nz V) (h2 : s ∈ Im p N Y) :
    ∃ o ∈ Op p N ⊓ nz V, cj s Y = cj o Y := by
  obtain ⟨o, ho, a, ha, rfl⟩ := id_mem_Im.1 h2
  exact ⟨o, ⟨ho, ((nz V).mul_mem_cancel_right (c.dead Y hY V hV hle hi ha)).1 h1⟩, by rw [cj_mul_left, mem_normaliser_iff_conj_eq.1 ha.2]⟩
variable {L : Lv x N} {k k' : ℕ} {G : CuspidalGraphOfGroups L.F1 k L.n1} {A : Fin (G.r + 1) → Subgroup π.ker}
  {X : GraphFlag k L.n1 → Subgroup π.ker} {G' : CuspidalGraphOfGroups L.F1 k' L.n1} {φ : Fin (G'.r + 1) → Fin (G.r + 1)}
namespace Bd
variable (h : Bd π N' L G A X G' φ)
include h

theorem exists_conj_vertex_of_hasNonvanishingFlag {V : Subgroup π.ker} (hV : HasNonvanishingFlag π x N N' V) : ∃ (m : N) (v : Fin (G.r + 1)),
    V = cj (m : π.ker) (A v) ∧ Im p N V = L.pre (cj (L.q m) (G.D v)) := by
  obtain ⟨v, ⟨u, hu, rfl⟩, -⟩ := h.rp.2 V hV
  exact ⟨⟨u, hu⟩, v, rfl, by rw [pre_cj_q_eq_cj_pre, (h.hD v).2, stabiliserImage_conj hu]⟩
theorem id_at {m : π.ker} (hm : m ∈ N) {v : Fin (G.r + 1)} {Y : Subgroup π.ker} (hY : Y ∈ LevelFlags π x N')
    (hle : Y ≤ cj m (A v)) (hi : Im p N Y ≠ Op p N) :
    ∃ b : GraphFlag k L.n1, G.vx b = v ∧ ∃ s ∈ N ⊓ nz (A v), Y = cj m (cj s (X b)) := by
  obtain ⟨b, ⟨e0, s, hs, e⟩, -⟩ := h.un v (cj m⁻¹ Y) (h.c.levelPair_conj_mem_levelFlags (inv_mem hm) hY)
    (by rw [← cj_le_cj_iff (f := m), cj_cj_inv₂]; exact hle) (id_Im_ne (inv_mem hm) hi)
  exact ⟨b, e0, s, hs, by rw [← e, cj_cj_inv₂]⟩
theorem id_ne (b : GraphFlag k L.n1) : Im p N (X b) ≠ Op p N := (h.fl b).2.2.2 ▸ (id_pre_ne L h.is.2.1).2 (h.fl b).2.2.1
theorem id_five {m : π.ker} (hm : m ∈ N) {v : Fin (G.r + 1)} (hv : Mid G v) :
    ∃ X1 ∈ LevelFlags π x N', ∃ X2 ∈ LevelFlags π x N', X1 ≤ cj m (A v) ∧ X2 ≤ cj m (A v) ∧
      Im p N X1 = Im p N (cj m (A v)) ∧ Im p N X2 = Im p N (cj m (A v)) ∧ (∀ s ∈ N ⊓ nz (cj m (A v)), X2 ≠ cj s X1) ∧
      ∀ Y ∈ LevelFlags π x N', Y ≤ cj m (A v) → Im p N Y ≠ Op p N →
        ∃ o ∈ Op p N ⊓ nz (cj m (A v)), Y = cj o X1 ∨ Y = cj o X2 := by
  obtain ⟨b1, b2, ne, v1, v2, u⟩ := id_mid hv
  have a : ∀ b : GraphFlag k L.n1, G.vx b = v → cj m (X b) ≤ cj m (A v) ∧ Im p N (cj m (X b)) = Im p N (cj m (A v)) :=
    fun b hb => ⟨cj_le_cj_iff.2 (hb ▸ (h.fl b).2.1), by
      rw [stabiliserImage_conj hm, stabiliserImage_conj hm, ← (h.fl b).2.2.2, ← hv.2.2 b hb, (h.hD v).2]⟩
  refine ⟨_, h.c.levelPair_conj_mem_levelFlags hm (h.fl b1).1, _, h.c.levelPair_conj_mem_levelFlags hm (h.fl b2).1, (a b1 v1).1, (a b2 v2).1, (a b1 v1).2, (a b2 v2).2,
    fun s hs e => ne ?_, fun Y hY hle hi => ?_⟩
  · have h2 := id_stab (N.inv_mem hm) hs
    rw [cj_inv_cj₂, inv_inv] at h2
    exact (h.un v _ (h.fl b2).1 (v2 ▸ (h.fl b2).2.1) (h.id_ne b2)).unique
      ⟨v1, _, h2, by rw [cj_mul_left, cj_mul_left, ← e, cj_inv_cj₂]⟩ ⟨v2, 1, one_mem _, (cj_one_left _).symm⟩
  · obtain ⟨b, hb, s, hs, rfl⟩ := h.id_at hm hY hle hi
    have h2 := id_stab hm hs
    obtain ⟨o, ho, e⟩ := h.c.id_U (h.c.levelPair_conj_mem_levelFlags hm (h.fl b).1) (h.c.levelPair_conj_mem_levelVertices hm (h.rp.1 v).1) (a b hb).1
      (id_Im_ne hm (h.id_ne b)) h2.2 ((a b hb).2 ▸ Subgroup.mem_sup_left h2)
    rw [cj_mul_left, cj_inv_cj₂, cj_mul_left] at e
    rcases u b hb with rfl | rfl
    · exact ⟨o, ho, Or.inl e⟩
    · exact ⟨o, ho, Or.inr e⟩
end Bd
end
end AbsoluteGrothendieck.LevelTreeComparison.Id
