import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.FlagGroups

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

theorem mem_procyclic_iff_conjNormal_mem (hH : MarkedSurfaceExtensionHypotheses p π α β x) {e : E} {y y' d : π.ker}
    (H : PwA y' (chF π e) (d⁻¹ * MulAut.conjNormal e y * d)) (z : π.ker) :
    z ∈ Cyc y ↔ MulAut.conjNormal (((d⁻¹ : π.ker) : E) * e) z ∈ Cyc y' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have h1 : Cyc (d⁻¹ * MulAut.conjNormal e y * d) = Cyc y' := procyclic_eq_of_profinitePow_unit (u := profiniteCyclotomicUnit (π e : padicAbsGaloisGroup p)) H
  rw [← h1]
  refine as_cyc_iff _ (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π _) ?_ z
  rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, inv_inv]

theorem mem_procyclic_iff_conj_of_edge_relation₂ (hH : MarkedSurfaceExtensionHypotheses p π α β x) {t y1 y2 : π.ker} (H : t * y2 * t⁻¹ * y1 = 1) (z : π.ker) :
    z ∈ Cyc y2 ↔ t * z * t⁻¹ ∈ Cyc y1 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  rw [eq_inv_of_mul_eq_one_right H, as_cyc_inv]
  refine ⟨conj_mem_cyc_conj_of_mem₂ t, fun hz => ?_⟩
  have := inv_conj_mem_cyc_of_mem_cyc_conj₂ hz
  rwa [show t⁻¹ * (t * z * t⁻¹) * t = z by group] at this

theorem mem_procyclic_opposite_flag_iff (hH : MarkedSurfaceExtensionHypotheses p π α β x) {a : E} {t t' y1 y2 y1' y2' : π.ker} (H : t * y2 * t⁻¹ * y1 = 1)
    (H' : t' * y2' * t'⁻¹ * y1' = 1) (hc : ∀ d : π.ker, d ∈ Cyc y1 ↔ MulAut.conjNormal a d ∈ Cyc y1')
    (z : π.ker) : z ∈ Cyc y2 ↔ MulAut.conjNormal ((t' : E)⁻¹ * a * t) z ∈ Cyc y2' := by
  rw [mem_procyclic_iff_conj_of_edge_relation₂ hH H, mem_procyclic_iff_conj_of_edge_relation₂ hH H', hc]
  refine iff_of_eq (congrArg (fun u : π.ker => u ∈ Cyc y1') (Subtype.ext ?_))
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem ac_same (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G) {a a' : E}
    (hae : π a' = π a) {y : π.ker} {b : GraphFlag k n}
    (h1 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a d ∈ Cyc (G.y b))
    (h2 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a' d ∈ Cyc (G.y b)) : ∃ c ∈ Cyc (G.y b), a' = (c : E) * a := by
  obtain ⟨c, hc⟩ : ∃ c : π.ker, a' = (c : E) * a :=
    ⟨⟨a' * a⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hae, mul_inv_cancel]⟩, by simp⟩
  have S := vertex_flag_stabilizer_properties hS hp hH hN
  have h3 : (c : E) ∈ St G b ⊓ π.ker := ⟨⟨S.2.2.2.2.1 c.2, (as_NE _ _).2 fun d => by
    obtain ⟨d, rfl⟩ := (MulAut.conjNormal a : MulAut π.ker).surjective d
    rw [← h1, h2, hc, map_mul, MulAut.mul_apply]⟩, c.2⟩
  rw [(S.2.2.2.2.2.2.1 b).2.2.2.1] at h3
  obtain ⟨d, hd, e⟩ := h3
  exact ⟨c, (Subtype.ext e : d = c) ▸ hd, hc⟩

theorem moved_vertex_unique (hR : IsRigidProfiniteGraph G) {a e : E} (hae : π e = π a) {v w w' : Fin (G.r + 1)}
    (h1 : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal a d ∈ G.D w)
    (h2 : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w') :
    w' = w ∧ ∃ c ∈ G.D w, a = (c : E) * e := by
  obtain ⟨c, hc⟩ : ∃ c : π.ker, a = (c : E) * e :=
    ⟨⟨a * e⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hae, mul_inv_cancel]⟩, by simp⟩
  have H := hR.1 w' w c⁻¹ fun d hd => by
    obtain ⟨d, rfl⟩ := (MulAut.conjNormal e : MulAut π.ker).surjective d
    have := (h1 d).1 ((h2 d).2 hd)
    rwa [hc, map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, ← inv_inv c, inv_inv c⁻¹] at this
  exact ⟨H.1, c, by simpa using inv_mem H.2, hc⟩

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem ac_nat {e e0 : E} (he : π e = π e0) {I : CuspidalGraphOfGroups.Iso G G}
    (H : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e0) (chF π e0) I) : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I := by
  obtain ⟨c, rfl⟩ : ∃ c : π.ker, e = (c : E) * e0 :=
    ⟨⟨e * e0⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩, by simp⟩
  obtain ⟨f, h1, h2⟩ := H
  have e1 : chF π ((c : E) * e0) = chF π e0 := by unfold chF; rw [he]
  have e2 : ∀ a z : π.ker, (c * a)⁻¹ * (MulAut.conjNormal ((c : E) * e0) : MulAut π.ker) z * (c * a) =
      a⁻¹ * (MulAut.conjNormal e0 : MulAut π.ker) z * a := fun a z => by
    rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂]
    group
  refine ⟨fun v => c * f v, fun v d => (h1 v d).trans (by rw [e2]), fun b => (h2 b).imp fun d hd => ⟨hd.1, ?_⟩⟩
  rw [e1, mul_assoc c, e2]
  exact hd.2

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
