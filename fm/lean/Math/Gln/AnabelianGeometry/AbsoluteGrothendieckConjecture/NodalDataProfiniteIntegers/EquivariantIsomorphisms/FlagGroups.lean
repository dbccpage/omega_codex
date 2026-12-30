import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.Stabilisers

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem moves_flag_of_graphIso (hH : MarkedSurfaceExtensionHypotheses p π α β x) {e : E} {u : ProfiniteInt₂ˣ} {I : CuspidalGraphOfGroups.Iso G G} (h : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I) (b : GraphFlag k n) :
    as_C G e b (I.τ b) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨f, h1, h2⟩ := h
  obtain ⟨d, hd, h3⟩ := h2 b
  have key : ∀ w : π.ker, MulAut.conjNormal (((f (G.vx b) * d : π.ker) : E)⁻¹ * e) w =
      (f (G.vx b) * d)⁻¹ * MulAut.conjNormal e w * (f (G.vx b) * d) := fun w => by
    rw [map_mul, MulAut.mul_apply, ← Subgroup.coe_inv, conjNormal_ker_eq_conj, inv_inv]
  refine ⟨((f (G.vx b) * d : π.ker) : E)⁻¹ * e, ?_, fun w => ?_, ?_⟩
  · rw [map_mul, map_inv, (f (G.vx b) * d).2, inv_one, one_mul]
  · rw [key, h1, I.hvx, show (f (G.vx b) * d)⁻¹ * MulAut.conjNormal e w * (f (G.vx b) * d) =
      d⁻¹ * ((f (G.vx b))⁻¹ * MulAut.conjNormal e w * f (G.vx b)) * d by group,
      Subgroup.mul_mem_cancel_right _ hd, Subgroup.mul_mem_cancel_left _ (inv_mem hd)]
  · rw [key]
    exact procyclic_eq_of_profinitePow_unit h3

theorem flag_eq_of_moves_one (hR : IsRigidProfiniteGraph G) {b b' : GraphFlag k n} (h : as_C G 1 b b') : b = b' := by
  obtain ⟨a, ha, h1, h2⟩ := h
  let f : π.ker := ⟨a, by rw [MonoidHom.mem_ker, ha, map_one]⟩
  obtain ⟨hv, hf⟩ := hR.1 (G.vx b) (G.vx b') f⁻¹ fun d hd => by
    rw [inv_inv]; exact (h1 d).1 hd
  rw [← hv] at hf
  refine (hR.2.2.2.2.1 b b' 1 hv.symm one_pos f⁻¹ hf ?_).1.symm
  rw [pow_one, inv_inv, ← h2]
  exact grp_self _

theorem moved_flag_unique (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hR : IsRigidProfiniteGraph G) {e : E} {b b' b'' : GraphFlag k n}
    (h : as_C G e b b') (h' : as_C G e b b'') : b' = b'' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact flag_eq_of_moves_one hR (mul_inv_cancel e ▸ as_C_mul (as_C_inv h) h')

theorem exists_moved_flag (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G)
    (e : E) (b : GraphFlag k n) : ∃ b' : GraphFlag k n, as_C G e b b' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact ((vertex_flag_stabilizer_properties hS hp hH hN).2.1 e).elim fun I hI0 =>
    ⟨_, moves_flag_of_graphIso hH (u := profiniteCyclotomicUnit (π e : padicAbsGaloisGroup p)) hI0.2.1 b⟩

theorem ker_mem_vertexGroup_of_stabilizes (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G)
    {v : Fin (G.r + 1)} {a : π.ker} (ha : (a : E) ∈ VertexStabiliser₂ G v) : a ∈ G.D v := by
  have h1 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := Subgroup.mem_inf.2 ⟨ha, a.2⟩
  rw [((vertex_flag_stabilizer_properties hS hp hH hN).2.2.2.2.2.1 v).2.2] at h1
  obtain ⟨d, hd, e⟩ := h1
  exact (Subtype.ext e : d = a) ▸ hd

theorem mem_vertexGroup_iff_mem_vertexStabilizer (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G)
    (v : Fin (G.r + 1)) (a : π.ker) : a ∈ G.D v ↔ (a : E) ∈ VertexStabiliser₂ G v :=
  ⟨fun ha => (inc G v ⟨a, ha⟩).2, ker_mem_vertexGroup_of_stabilizes hS hp hH hN⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
