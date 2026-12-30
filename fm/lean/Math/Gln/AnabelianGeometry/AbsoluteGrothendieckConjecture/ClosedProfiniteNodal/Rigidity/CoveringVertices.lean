import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Rigidity.CoveringVertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Rigidity.Coverings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

variable {p : ℕ} [Fact p.Prime]

theorem pow_ne_one_of_proP_surfaceGroup {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F)
    (hM : ClosedGroupLevels.IsClosedProPSurfacePresentation p α β x) {y : F} (hy : y ≠ 1) {a : ℕ} (ha : 0 < a) : y ^ a ≠ 1 := by
  intro h
  obtain ⟨e, -, he1, -, hi⟩ := (NodalSurfaceGroup.nodal_malnormality p F g _ _ hP hM.2).2.2.1 y
  have : Multiplicative.ofAdd (1 : ℤ_[p]) ^ a = 1 := hi hy (by rw [map_pow, he1, h, map_one])
  rw [← ofAdd_nsmul, nsmul_one, ofAdd_eq_one, Nat.cast_eq_zero] at this
  omega

theorem covering_vertices_rigid_of_no_legs (h2 : Con_Cut) (h4 : Cpl_Cut p) (hp : p ≠ 2) {N : Subgroup F} (hN : IsOpen (N : Set F))
    {k n : ℕ} {S : NodalGraphShape k n} (A : Grd N S) {x : Fin n → N} (hn : n = 0) (hk : 0 < k) (hS : HasHyperbolicVertexGroups A.gr x) (hP : PresAll A.gr) :
    hasRigidVertices A := by
  obtain ⟨F1, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p F N hN).1
  obtain ⟨g1, α1, β1, x1, A1, d, hP1, hM, hG, hR, hD, hy, -⟩ := h4 h2 hp F N F1 q k n S A x hN hq hn hk hS hP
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
  · exact (hR.2.1 e w _ _ (pow_ne_one_of_proP_surfaceGroup hP1 hM (hG.2.1.1 e).1.1 hm) (pow_mem (grp_self _) m) (key _ w u m h)).imp
      And.left And.left
  · have := j.pos
    omega

variable {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n} {N : Subgroup F} {S : NodalGraphShape k' n'} {A : Grd N S}
  {pv : Fin (S.r + 1) → Fin (G.r + 1)} {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
