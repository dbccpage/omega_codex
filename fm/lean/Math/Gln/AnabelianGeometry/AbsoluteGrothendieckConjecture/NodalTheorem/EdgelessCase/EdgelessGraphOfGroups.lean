import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.FaithfulTowerSystems.GraphFixingElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreservesCuspClasses₂)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.FaithfulTowerSystems AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching

variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} {G : CuspidalGraphOfGroups F 0 n}

theorem vertex_eq_zero_of_edgeless_connected (h : G.Conn p) (v : Fin (G.r + 1)) : v = 0 := by
  by_contra hv
  have := h (fun w _ => if w = 0 then 1 else 0) (fun w => IsLocallyConstant.const _) (fun _ _ _ _ => rfl)
    (fun e => e.elim0) v 0 1 1
  simp [hv] at this

theorem vertexGroup_eq_top_of_edgeless_connected [CompactSpace F] [TotallyDisconnectedSpace F] (h : G.Conn p) (hc : IsClosed (G.D 0 : Set F))
    (v : Fin (G.r + 1)) : G.D v = ⊤ := by
  classical
  rw [vertex_eq_zero_of_edgeless_connected h v, eq_top_iff]
  refine le_of_le_of_eq (le_sInf ?_) (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨G.D 0, hc⟩).symm
  rintro V ⟨hV, hle⟩ f -
  have hle' : G.D 0 ≤ V := hle
  by_contra hf
  have := h (fun _ z => if z ∈ V then 1 else 0)
    (fun _ => (IsLocallyConstant.iff_exists_open _).2 fun z => by
      by_cases hz : z ∈ V
      · exact ⟨V, hV, hz, fun w hw => by rw [if_pos hz, if_pos (show w ∈ V from hw)]⟩
      · exact ⟨(V : Set F)ᶜ, (Subgroup.isClosed_of_isOpen _ hV).isOpen_compl, hz,
          fun w hw => by rw [if_neg hz, if_neg (show w ∉ V from hw)]⟩)
    (fun w z d hd => by
      rw [vertex_eq_zero_of_edgeless_connected h w] at hd
      simp only [V.mul_mem_cancel_right (hle' hd)])
    (fun e => e.elim0) 0 0 f 1
  simp [hf, V.one_mem] at this

theorem vertexGenus_eq_of_edgeless_connected (h : G.Conn p) {g : ℕ} (hg : G.Cnt g) : G.gv 0 = g := by
  have h0 : G.r = 0 := congrArg Fin.val (vertex_eq_zero_of_edgeless_connected h (Fin.last G.r))
  have h1 : (∑ v : Fin (G.r + 1), G.gv v) = G.gv 0 := Fintype.sum_eq_single 0 fun w hw => absurd (vertex_eq_zero_of_edgeless_connected h w) hw
  have h2 : (∑ v : Fin (G.r + 1), G.gv v) + 0 = g + G.r := hg
  omega

theorem exists_equiv_legs_of_edgeless_connected (h : G.Conn p) : ∃ σ : Fin n ≃ Fin (G.nv 0), ∀ j : Fin n, (G.ev 0 (σ j)).1 = Sum.inr j := by
  let f : Fin n → Fin (G.nv 0) := fun j => (G.ev 0).symm ⟨Sum.inr j, vertex_eq_zero_of_edgeless_connected h _⟩
  have hf : ∀ j : Fin n, (G.ev 0 (f j)).1 = Sum.inr j := fun j => by simp [f]
  refine ⟨Equiv.ofBijective f ⟨fun a b e => Sum.inr_injective (by rw [← hf a, ← hf b, e]), fun i => ?_⟩, hf⟩
  rcases hb : (G.ev 0 i).1 with e | j
  · exact e.1.elim0
  · exact ⟨j, (G.ev 0).injective (Subtype.ext ((hf j).trans hb.symm))⟩
end

theorem mem_vertexStabilizer_of_edgeless {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* Γ} {n : ℕ} {G : CuspidalGraphOfGroups π.ker 0 n} {x : Fin n → π.ker} (hD : ∀ v : Fin (G.r + 1), G.D v = ⊤)
    (hx : ∀ j : Fin n, IsConj (G.y (Sum.inr j)) (x j)) (hK : ∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e))
    (v : Fin (G.r + 1)) (e : E) : e ∈ VertexStabiliser₂ G v := by
  have hN : ∀ (w : Fin (G.r + 1)) (a : E), a ∈ ExtensionNormaliser π (G.D w) := fun w a =>
    (MarkedGraphOfGroups.as_NE _ _).2 fun d => by simp [hD w]
  refine ⟨Subgroup.mem_iInf.2 fun b => ?_, hN v e⟩
  rcases b with b | j
  · exact b.1.elim0
  obtain ⟨c, hc⟩ := isConj_iff.1 (hx j).symm
  obtain ⟨f, hf⟩ := hK e j
  let a : π.ker := MulAut.conjNormal e c * f * c⁻¹
  have h1 : (a : E)⁻¹ * e ∈ ExtensionNormaliser π (Cyc (G.y (Sum.inr j))) := (MarkedGraphOfGroups.as_NE _ _).2 fun d => by
    rw [cn_key, ← hc, mem_procyclic_conj_iff, mem_procyclic_conj_iff, hf, mem_procyclic_conj_iff, map_mul, map_mul, map_inv]
    refine Iff.of_eq (congrArg (· ∈ Cyc (x j)) ?_)
    simp only [a]
    group
  have h2 : e = (a : E) * ((a : E)⁻¹ * e) := by group
  rw [h2]
  exact mul_mem (Subgroup.mem_sup_right a.2) (Subgroup.mem_sup_left ⟨hN _ _, h1⟩)

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessGraphOfGroups
