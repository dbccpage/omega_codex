import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.ActionOnGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.CommonExponent

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups Legs E1 as_C as_C0 conjNormal_ker_eq_conj as_C_mul as_C_inv)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (MkAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups Perm Onto)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker] {k n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {x : Fin n → π.ker}

theorem st_act (hn : n = 0) (hk : 0 < k) (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G) (hC : G.Conn p)
    (hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v) (hP : Perm π G.vx G.D fun b : GraphFlag k n => Cyc (G.y b)) (e : E) :
    ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G), Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I := by
  have hM : MkAll p π x := fun _ j => absurd j.pos (by omega)
  have hv : ∀ (e : E) (v : Fin (G.r + 1)), ∃ (w : Fin (G.r + 1)) (f : π.ker), ∀ d ∈ G.D v,
      f⁻¹ * MulAut.conjNormal e d * f ∈ G.D w := fun e v => by
    obtain ⟨b, rfl⟩ := G.ev v ⟨0, hnv v⟩
    obtain ⟨b', f, h, -⟩ := hP e b
    exact ⟨_, f, fun d hd => (h d).1 hd⟩
  refine st_core hn hk hS hS hR hR hC hnv (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π e)
    (st_half hM hS hR hP e) (fun i => (st_half hM hS hR hP e⁻¹ i).imp fun _ h => st_cc_back e h) (hv e) fun w => ?_
  have h := hv e⁻¹ w
  rw [map_inv] at h
  exact h

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
