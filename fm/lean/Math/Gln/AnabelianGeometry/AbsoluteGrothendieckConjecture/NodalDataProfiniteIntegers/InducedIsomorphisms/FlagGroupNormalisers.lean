import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InducedExistenceUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Uniqueness

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hyperbolic_isAffineMarkedExtension {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (h : MarkedSurfaceExtensionHypotheses p π α β x) : IsAffineMarkedExtension p π α β x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}

theorem mem_procyclic_flag_of_mem_vertexGroup (hR : IsRigidProfiniteGraph G) {b : GraphFlag k n} {f : F} (hf : f ∈ G.D (G.vx b)) (h : f⁻¹ * G.y b * f ∈ Cyc (G.y b)) :
    f ∈ Cyc (G.y b) := (hR.2.2.2.2.1 b b 1 rfl one_pos f hf (by rwa [pow_one])).2

theorem procyclic_flag_le_vertexGroup (hc : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F)) (b : GraphFlag k n) : Cyc (G.y b) ≤ G.D (G.vx b) :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy _)) (hc _)

theorem edge_flagGroup_self_normalizing (hR : IsRigidProfiniteGraph G) (hc : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F)) (hE : ex_Rel G) {e : Fin k} {f : F}
    (h : f⁻¹ * G.y (Sum.inl (e, true)) * f ∈ Cyc (G.y (Sum.inl (e, true)))) : f ∈ Cyc (G.y (Sum.inl (e, true))) := by
  rcases hR.2.1 e (G.vt e) f 1 one_pos (by rw [pow_one]; exact procyclic_flag_le_vertexGroup hc _ h) with ⟨-, h1⟩ | ⟨h0, h1⟩
  · exact mem_procyclic_flag_of_mem_vertexGroup hR h1 h
  · have h2 : ((G.t e)⁻¹ * f)⁻¹ * G.y (Sum.inl (e, false)) ^ 1 * ((G.t e)⁻¹ * f) ∈ Cyc (G.y (Sum.inl (e, true))) := by
      have h3 := inv_mem h
      rw [eq_inv_of_mul_eq_one_right (hE e)] at h3 ⊢
      rwa [show ((G.t e)⁻¹ * f)⁻¹ * G.y (Sum.inl (e, false)) ^ 1 * ((G.t e)⁻¹ * f) =
        (f⁻¹ * (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹)⁻¹ * f)⁻¹ by group]
    have h4 := (hR.2.2.2.2.1 (Sum.inl (e, false)) (Sum.inl (e, true)) 1 h0 one_pos _ (by
      rw [h0] at h1; exact h1) h2).1
    simp at h4

theorem flagGroup_self_normalizing (hR : IsRigidProfiniteGraph G) (hc : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F)) (hE : ex_Rel G) {b : GraphFlag k n} {f : F}
    (h : f⁻¹ * G.y b * f ∈ Cyc (G.y b)) : f ∈ Cyc (G.y b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · have e1 : Cyc (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) = Cyc (G.y (Sum.inl (e, true))) := by
      rw [eq_inv_of_mul_eq_one_left (hE e)]
      exact as_cyc_inv _
    have h1 := edge_flagGroup_self_normalizing hR hc hE (e := e) (f := G.t e * f * (G.t e)⁻¹) (by
      have h2 := inv_mem (conj_mem_cyc_conj_of_mem₂ (G.t e) h)
      rw [e1] at h2
      convert h2 using 1
      rw [eq_inv_of_mul_eq_one_right (hE e)]
      group)
    have h3 := conj_mem_cyc_conj_of_mem₂ (G.t e)⁻¹ (e1.symm ▸ h1)
    rwa [show (G.t e)⁻¹ * (G.t e * f * (G.t e)⁻¹) * (G.t e)⁻¹⁻¹ = f by group,
      show (G.t e)⁻¹ * (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) * (G.t e)⁻¹⁻¹ = G.y (Sum.inl (e, false)) by
        group] at h3
  · exact edge_flagGroup_self_normalizing hR hc hE h
  · exact mem_procyclic_flag_of_mem_vertexGroup hR (hR.2.2.2.1 j _ f 1 one_pos (by rw [pow_one]; exact procyclic_flag_le_vertexGroup hc _ h)).2 h

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
