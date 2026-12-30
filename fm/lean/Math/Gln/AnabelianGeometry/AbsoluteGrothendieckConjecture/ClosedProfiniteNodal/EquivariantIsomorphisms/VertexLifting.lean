import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.Surjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivariantIsomorphisms.EqualImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.UnitScaling

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem exists_lift_vertexStabiliser_iso (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hLf : NodalCurveGraphOfGroups.CurveIsoLiftsToExtensions p) (hS : Stab_Cut p) (hp : p ≠ 2)
    (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (hC' : IsCurveStabilizerProfinite C' ε h')
    (δ : GraphFieldBijection C C') (u : ProfiniteInt₂ˣ) (hδ : DIs δ ε (fun v : Fin (G.r + 1) => u * h v) h') (hE : δ.Eqv) (v : Fin (G.r + 1)) :
    ∃ (T : Fx (C v).π ≃+* Fx (C' (δ.I.σ v)).π) (Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (δ.I.σ v))
      (φ : G.D v ≃* G'.D (δ.I.σ v)), (C v).OverT (C' (δ.I.σ v)) (δ.ψ v) T ∧ Continuous Θ ∧ Continuous φ ∧
      (∀ e : VertexStabiliser₂ G v, (C v).ConjugatesAction (C' (δ.I.σ v)) T e (Θ e)) ∧
      (∀ d : G.D v, Θ (inc G v d) = inc G' (δ.I.σ v) (φ d)) ∧
      (∀ e : VertexStabiliser₂ G v, prj π' (VertexStabiliser₂ G' (δ.I.σ v)) (Θ e) = prj π (VertexStabiliser₂ G v) e) ∧
      ∀ c : FlagAtVertex G v, ∃ d : G'.D (δ.I.σ v),
        PwA (yAt G' (δ.I.σ v) (as_tau δ.I v c)) u (d * φ (yAt G v c) * d⁻¹) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hsat := fun {e : E} {e' : E'} => mem_graphFixingSubgroup_iff_of_equivariant_dataIso (e := e) (e' := e') hIs hS hp hH hG hH' hG' hε hC hC' hδ hE
  have := compactSpace_vertexGroup_nodal hH hG v
  have := compactSpace_vertexStabiliser_nodal hS hp hH hG v
  have := compactSpace_vertexGroup_nodal hH' hG' (δ.I.σ v)
  have := compactSpace_vertexStabiliser_nodal hS hp hH' hG' (δ.I.σ v)
  have q0 := hC' (δ.I.σ v)
  rw [(hδ.2.1 v).2.1] at q0
  choose w hw using fun c : FlagAtVertex G' (δ.I.σ v) => exists_profinitePow (yAt G' (δ.I.σ v) c) u
  have q := isA_of_unit_pow_generators q0 hw
  have key := hLf hp (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v) (C v) (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h v) (G.gv v)
    (G'.D (δ.I.σ v)) (VertexStabiliser₂ G' (δ.I.σ v)) (FlagAtVertex G' (δ.I.σ v)) (C' (δ.I.σ v)) (inc G' (δ.I.σ v))
    (prj π' (VertexStabiliser₂ G' (δ.I.σ v))) w (G'.gv (δ.I.σ v)) ε (δ.ψ v) (as_tau δ.I v) hε (hC v)
    (cvA_vertexStabiliser_nodal hS hp hH hG v) q (cvA_of_unit_pow_generators (cvA_vertexStabiliser_nodal hS hp hH' hG' _) hw)
    (le_antisymm (range_proj_vertexStabiliser_le hS hp hH' hG' (fun _ _ a => (hsat a).1) _ _)
      (range_proj_vertexStabiliser_le hS hp hH hG (fun _ _ a => (hsat a.symm).2) _ _)) (hδ.2.1 v).1
    (fun e e' a => (hδ.2.1 v).2.2.1 e e' (Subtype.ext a)) fun c => (hδ.2.1 v).2.2.2 c _ (as_tau_val _ _ _)
  exact key.imp fun T a => a.imp fun Θ a => a.imp fun φ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1,
    a.2.2.2.2.2.1, fun c => (isConj_iff.1 (a.2.2.2.2.2.2 c)).imp fun d hd => by rw [hd]; exact hw _⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
