import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.EqualImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivariantIsomorphisms.ActionOnCurves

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

theorem flag_action_map_of_equivariant_dataIso (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (hC' : IsCurveStabilizerProfinite C' ε h') {δ : GraphFieldBijection C C'} {h0 : Fin (G.r + 1) → ProfiniteInt₂ˣ}
    (hδ : DIs δ ε h0 h') (hq : δ.Eqv)
    {e : E} {e' : E'} (he : π' e' = π e) {b b2 : GraphFlag k n} (hb : as_C G e b b2) :
    as_C G' e' (δ.I.τ b) (δ.I.τ b2) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨a, ha, h1⟩ := hb
  refine (exists_unique_curve_move₂ hIs hS hp hH hG hε hC h1.1).elim fun A hA => ?_
  refine (hA.2.1.2.2 ⟨b, rfl⟩).elim fun b3 h3 => ?_
  have e3 : b3 = ⟨b2, rfl⟩ := Subtype.ext (flag_conjugate_unique hH (flagStabiliser_properties hS hp hH hG).1
    h3.1 ⟨a, rfl, h1⟩)
  have h4 := h3.2
  rw [e3] at h4
  refine (hq a _ _ A hA.1).elim fun e2 c => c.elim fun A' c => ?_
  refine ((curve_move_properties₂ hIs hS hp hH' hG' hε hC' c.2.1).2.2 ⟨δ.I.τ b, δ.I.hvx b⟩).elim fun b4 h5 => ?_
  have e4 : b4 = ⟨δ.I.τ b2, δ.I.hvx b2⟩ := by
    have k2 := (hδ.2.1 _).2.2.2 ⟨b, rfl⟩ ⟨δ.I.τ b, δ.I.hvx b⟩ rfl
    have k3 := (hδ.2.1 _).2.2.2 ⟨b2, rfl⟩ ⟨δ.I.τ b2, δ.I.hvx b2⟩ rfl
    exact (hC' _).2.1 (Subtype.ext (valuationSubring_eq_of_commuting_square c.2.2 h4 k2 k3 h5.2))
  obtain ⟨a', ha', h6⟩ := h5.1
  rw [e4] at h6
  exact ⟨a', by rw [ha', c.1, ha, he], h6⟩

theorem mem_graphFixingSubgroup_iff_of_equivariant_dataIso (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (hC' : IsCurveStabilizerProfinite C' ε h') {δ : GraphFieldBijection C C'} {h0 : Fin (G.r + 1) → ProfiniteInt₂ˣ}
    (hδ : DIs δ ε h0 h') (hq : δ.Eqv)
    {e : E} {e' : E'} (he : π' e' = π e) : e ∈ E1 G ↔ e' ∈ E1 G' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  rw [as_E1, as_E1, δ.I.τ.surjective.forall]
  refine forall_congr' fun b => ⟨flag_action_map_of_equivariant_dataIso hIs hS hp hH hG hH' hG' hε hC hC' hδ hq he, fun h1 => ?_⟩
  obtain ⟨b2, h2⟩ := exists_flag_conjugate hS hp hH hG e b
  have h3 := flag_conjugate_unique hH' (flagStabiliser_properties hS hp hH' hG').1
    (flag_action_map_of_equivariant_dataIso hIs hS hp hH hG hH' hG' hε hC hC' hδ hq he h2) h1
  exact δ.I.τ.injective h3 ▸ h2

theorem range_proj_vertexStabiliser_le (hS : Stab_Cut p) (hp : p ≠ 2) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G') (h1 : ∀ (e : E) (e' : E'), π' e' = π e → e ∈ E1 G → e' ∈ E1 G')
    (v : Fin (G.r + 1)) (w : Fin (G'.r + 1)) : (prj π (VertexStabiliser₂ G v)).range ≤ (prj π' (VertexStabiliser₂ G' w)).range := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨e, he⟩ := hH'.2.2.1 (π a)
  have h2 : π' e ∈ (VertexStabiliser₂ G' w).map π' := by
    rw [((flagStabiliser_properties hS hp hH' hG').2.2.2.2.2.1 w).2.1]
    exact ⟨e, h1 a e he a.2.1, rfl⟩
  obtain ⟨c, hc, e1⟩ := h2
  exact ⟨⟨c, hc⟩, by rw [as_prj, as_prj, e1, he]⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
