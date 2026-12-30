import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.BivalentVertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.StabiliserImageGraph

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Id (id_big_inj id_mid id_rig id_stab)
end AbsoluteGrothendieck.ClosedGroupLevels.Id
namespace AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd
end AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd
namespace AbsoluteGrothendieck.ClosedGroupLevels.Id.Cx
end AbsoluteGrothendieck.ClosedGroupLevels.Id.Cx

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem Cx.id_U (c : Cx π x N N') {Y V : Subgroup π.ker} (hY : Y ∈ LevelFlags₂ π x N') (hV : V ∈ LevelVertices₂ π x N') (hle : Y ≤ V)
    (hi : Im p N Y ≠ Op p N) {s : π.ker} (h1 : s ∈ nz V) (h2 : s ∈ Im p N Y) :
    ∃ o ∈ Op p N ⊓ nz V, cj s Y = cj o Y := by
  obtain ⟨o, ho, a, ha, rfl⟩ := id_mem_Im.1 h2
  exact ⟨o, ⟨ho, ((nz V).mul_mem_cancel_right (c.dead Y hY V hV hle hi ha)).1 h1⟩, by rw [cj_mul_left, mem_normaliser_iff_conj_eq.1 ha.2]⟩
variable {L : Lv x N} {k k' : ℕ} {G : CuspidalGraphOfGroups L.F1 k L.n1} {A : Fin (G.r + 1) → Subgroup π.ker}
  {X : GraphFlag k L.n1 → Subgroup π.ker} {G' : CuspidalGraphOfGroups L.F1 k' L.n1} {φ : Fin (G'.r + 1) → Fin (G.r + 1)}
namespace Bd
variable (h : Bd π N' L G A X G' φ)
include h

theorem exists_conj_vertex_of_alive {V : Subgroup π.ker} (hV : HasNontrivialFlagStabiliser π x N N' V) : ∃ (m : N) (v : Fin (G.r + 1)),
    V = cj (m : π.ker) (A v) ∧ Im p N V = L.pre (cj (L.q m) (G.D v)) := by
  obtain ⟨v, ⟨u, hu, rfl⟩, -⟩ := h.rp.2 V hV
  exact ⟨⟨u, hu⟩, v, rfl, by rw [pre_cj_q_eq_cj_pre, (h.hD v).2, stabiliserImage_conj hu]⟩
theorem id_at {m : π.ker} (hm : m ∈ N) {v : Fin (G.r + 1)} {Y : Subgroup π.ker} (hY : Y ∈ LevelFlags₂ π x N')
    (hle : Y ≤ cj m (A v)) (hi : Im p N Y ≠ Op p N) :
    ∃ b : GraphFlag k L.n1, G.vx b = v ∧ ∃ s ∈ N ⊓ nz (A v), Y = cj m (cj s (X b)) := by
  obtain ⟨b, ⟨e0, s, hs, e⟩, -⟩ := h.un v (cj m⁻¹ Y) (h.c.conj_mem_levelFlags_of_pair (inv_mem hm) hY)
    (by rw [← cj_le_cj_iff (f := m), cj_cj_inv₂]; exact hle) (id_Im_ne (inv_mem hm) hi)
  exact ⟨b, e0, s, hs, by rw [← e, cj_cj_inv₂]⟩
theorem id_ne (b : GraphFlag k L.n1) : Im p N (X b) ≠ Op p N := (h.fl b).2.2.2 ▸ (id_pre_ne L h.is.2.1).2 (h.fl b).2.2.1
theorem id_five {m : π.ker} (hm : m ∈ N) {v : Fin (G.r + 1)} (hv : Mid G v) :
    ∃ X1 ∈ LevelFlags₂ π x N', ∃ X2 ∈ LevelFlags₂ π x N', X1 ≤ cj m (A v) ∧ X2 ≤ cj m (A v) ∧
      Im p N X1 = Im p N (cj m (A v)) ∧ Im p N X2 = Im p N (cj m (A v)) ∧ (∀ s ∈ N ⊓ nz (cj m (A v)), X2 ≠ cj s X1) ∧
      ∀ Y ∈ LevelFlags₂ π x N', Y ≤ cj m (A v) → Im p N Y ≠ Op p N →
        ∃ o ∈ Op p N ⊓ nz (cj m (A v)), Y = cj o X1 ∨ Y = cj o X2 := by
  obtain ⟨b1, b2, ne, v1, v2, u⟩ := id_mid hv
  have a : ∀ b : GraphFlag k L.n1, G.vx b = v → cj m (X b) ≤ cj m (A v) ∧ Im p N (cj m (X b)) = Im p N (cj m (A v)) :=
    fun b hb => ⟨cj_le_cj_iff.2 (hb ▸ (h.fl b).2.1), by
      rw [stabiliserImage_conj hm, stabiliserImage_conj hm, ← (h.fl b).2.2.2, ← hv.2.2 b hb, (h.hD v).2]⟩
  refine ⟨_, h.c.conj_mem_levelFlags_of_pair hm (h.fl b1).1, _, h.c.conj_mem_levelFlags_of_pair hm (h.fl b2).1, (a b1 v1).1, (a b2 v2).1, (a b1 v1).2, (a b2 v2).2,
    fun s hs e => ne ?_, fun Y hY hle hi => ?_⟩
  · have h2 := id_stab (N.inv_mem hm) hs
    rw [cj_inv_cj₂, inv_inv] at h2
    exact (h.un v _ (h.fl b2).1 (v2 ▸ (h.fl b2).2.1) (h.id_ne b2)).unique
      ⟨v1, _, h2, by rw [cj_mul_left, cj_mul_left, ← e, cj_inv_cj₂]⟩ ⟨v2, 1, one_mem _, (cj_one_left _).symm⟩
  · obtain ⟨b, hb, s, hs, rfl⟩ := h.id_at hm hY hle hi
    have h2 := id_stab hm hs
    obtain ⟨o, ho, e⟩ := h.c.id_U (h.c.conj_mem_levelFlags_of_pair hm (h.fl b).1) (h.c.conj_mem_levelVertices_of_pair hm (h.rp.1 v).1) (a b hb).1
      (id_Im_ne hm (h.id_ne b)) h2.2 ((a b hb).2 ▸ Subgroup.mem_sup_left h2)
    rw [cj_mul_left, cj_inv_cj₂, cj_mul_left] at e
    rcases u b hb with rfl | rfl
    · exact ⟨o, ho, Or.inl e⟩
    · exact ⟨o, ho, Or.inr e⟩
end Bd
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
