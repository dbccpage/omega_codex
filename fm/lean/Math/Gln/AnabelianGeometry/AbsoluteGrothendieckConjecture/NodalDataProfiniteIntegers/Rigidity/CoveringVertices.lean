import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Rigidity.FlagGroupsAtVertex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

def hasRigidVertices {k n : ℕ} {S : NodalGraphShape k n} (A : Grd F S) : Prop :=
  (∀ (w w' : Fin (S.r + 1)) (u : F), (∀ a ∈ A.D w, u⁻¹ * a * u ∈ A.D w') → w = w') ∧
  (∀ (e : Fin k) (w : Fin (S.r + 1)) (u : F) (m : ℕ), 0 < m → u⁻¹ * A.y (Sum.inl (e, true)) ^ m * u ∈ A.D w →
    w = S.vt e ∨ w = S.vo e) ∧
  ∀ (j : Fin n) (w : Fin (S.r + 1)) (u : F) (m : ℕ), 0 < m → u⁻¹ * A.y (Sum.inr j) ^ m * u ∈ A.D w → w = S.vl j

variable {p : ℕ} [Fact p.Prime]

theorem hasRigidVertices_of_open_subgroup (h2 : Con_Cut) (h4 : Cpl_Cut p) (hp : p ≠ 2) {N : Subgroup F} (hN : IsOpen (N : Set F))
    {k n : ℕ} {S : NodalGraphShape k n} (A : Grd N S) {x : Fin n → N} (hn : 1 ≤ n) (hS : HasHyperbolicVertexGroups A.gr x) (hP : PresAll A.gr) :
    hasRigidVertices A := by
  obtain ⟨F1, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p F N hN).1
  obtain ⟨g1, α1, β1, x1, A1, d, hP1, hM, hG, hR, hD, hy, -⟩ := h4 h2 hp F N F1 q k n S A x hN hq hn hS hP
  have key : ∀ (b : GraphFlag k n) (w : Fin (S.r + 1)) (u : N) (m : ℕ), u⁻¹ * A.y b ^ m * u ∈ A.D w →
      (q (d b * u))⁻¹ * A1.y b ^ m * q (d b * u) ∈ A1.D w := fun b w u m h => by
    rw [(hD w).1, (hy b).2]
    refine ⟨_, h, ?_⟩
    rw [← map_pow, conj_pow, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    group
  refine ⟨fun w w' u h => (hR.1 w w' (q u) fun c hc => ?_).1, fun e w u m hm h => ?_, fun j w u m hm h => ?_⟩
  · change c ∈ A1.D w at hc
    change _ ∈ A1.D w'
    rw [(hD w).1] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    rw [(hD w').1]
    exact ⟨_, h a ha, by simp only [map_mul, map_inv]⟩
  · exact (hR.2.1 e w _ _ (pow_ne_one_of_proP_markSys hP1 hM (hG.2.1.1 e).1.1 hm) (pow_mem (grp_self _) m) (key _ w u m h)).imp
      And.left And.left
  · have h1 : A1.y (Sum.inr j) ≠ 1 := fun e => (grp_cusp_max p hp hP1 hM j).1 (by
      have := hG.2.2.2.2.2.2 j
      change IsConj (A1.y (Sum.inr j)) _ at this
      rwa [e, isConj_one_right] at this)
    exact (hR.2.2.2 j w _ _ (pow_ne_one_of_proP_markSys hP1 hM h1 hm) (pow_mem (grp_self _) m) (key _ w u m h)).1

variable {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n} {N : Subgroup F} {S : NodalGraphShape k' n'} {A : Grd N S}
  {pv : Fin (S.r + 1) → Fin (G.r + 1)} {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}

theorem vertex_eq_of_covering_rigid (hC : Cov G N S A pv fv pb fb) (hL : hasRigidVertices A) {v w : Fin (G.r + 1)} {f : F}
    (h : ∀ d ∈ G.D v, f⁻¹ * d * f ∈ G.D w) : v = w ∧ memSubgroupProduct N (G.D w) f := by
  obtain ⟨w1, ⟨rfl, u1, hu1, d1, hd1, e1⟩, -⟩ := hC.2.1 v 1
  obtain ⟨w2, ⟨rfl, u2, hu2, d2, hd2, rfl⟩, -⟩ := hC.2.1 w f
  let a1 : N := ⟨u1, hu1⟩
  let a2 : N := ⟨u2, hu2⟩
  obtain rfl : w1 = w2 := hL.1 w1 w2 (a1⁻¹ * a2) fun a ha => by
    have k1 := (conj_mem_vertexGroup_covering_iff hC (u := a1) (a := a1 * a * a1⁻¹) hd1).2 (by simpa [mul_assoc] using ha)
    rw [← show (1 : F) = a1 * fv w1 * d1 from e1, inv_one, one_mul, mul_one] at k1
    have k2 := (conj_mem_vertexGroup_covering_iff hC (u := a2) (a := a1 * a * a1⁻¹) hd2).1 (h _ k1)
    convert k2 using 1
    group
  refine ⟨rfl, u2 * u1⁻¹, mul_mem hu2 (inv_mem hu1), d1⁻¹ * d2, mul_mem (inv_mem hd1) hd2, ?_⟩
  rw [show d1⁻¹ = u1 * fv w1 from inv_eq_of_mul_eq_one_left e1.symm]
  group

theorem conj_flag_pow_mem_covering_vertexGroup (hC : Cov G N S A pv fv pb fb) {b : GraphFlag k' n'} {w : Fin (S.r + 1)} {u1 u2 : N} {z d : F} {m : ℕ}
    (hz : z ∈ Cyc (G.y (pb b))) (e : (1 : F) = u1 * fb b * z) (hd : d ∈ G.D (pv w))
    (h : ((u2 : F) * fv w * d)⁻¹ * G.y (pb b) ^ m * (u2 * fv w * d) ∈ G.D (pv w)) :
    (u1⁻¹ * u2)⁻¹ * A.y b ^ m * (u1⁻¹ * u2) ∈ A.D w := by
  have k1 := conj_cusp_element_pow_mem (U := N) hz e h
  rw [← (hC.2.2.1 b).2.2] at k1
  have k2 := (conj_mem_vertexGroup_covering_iff hC (u := u2) (a := u1 * A.y b ^ m * u1⁻¹) hd).1 k1
  convert k2 using 1
  group

theorem covering_flag_vertex_eq_and_mem (hC : Cov G N S A pv fv pb fb) (hD : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F)) {b : GraphFlag k' n'}
    {u1 u2 z d : F} (hu1 : u1 ∈ N) (hu2 : u2 ∈ N) (hz : z ∈ Cyc (G.y (pb b))) (e : (1 : F) = u1 * fb b * z)
    (hd : d ∈ G.D (pv (S.vx b))) :
    pv (S.vx b) = G.vx (pb b) ∧ memSubgroupProduct N (G.D (pv (S.vx b))) (u2 * fv (S.vx b) * d) := by
  obtain ⟨c, hc, e1⟩ := covering_exists_flag_factor hC b hd u2
  have hz1 : z ∈ G.D (pv (S.vx b)) := (hC.2.2.1 b).1 ▸ ProfiniteSurfaceGroupLocal.Malnormality.procyclic_le_of_isClosed₄ (hD _) (G.hy _) hz
  refine ⟨(hC.2.2.1 b).1.symm, u2 * u1⁻¹, mul_mem hu2 (inv_mem hu1), z⁻¹ * c, mul_mem (inv_mem hz1) hc, ?_⟩
  rw [e1, show z⁻¹ = u1 * fb b from inv_eq_of_mul_eq_one_left e.symm]
  group

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
