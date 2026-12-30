import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.StabiliserExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.FiniteOrbitLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.VertexCuspGroups

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

theorem noStableNoncuspidalClass_vertexStabilizer (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c) (hR : G.Rig)
    (hE1 : IsOpen (E1 G : Set E)) (v : Fin (G.r + 1)) (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype)
    (hmap : (VertexStabiliser₂ G v).map π = (E1 G).map π) :
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p (vertexStabilizerProj G v) (fun j : Fin (G.nv v) => vertexGroupEquivKer hv (G.z v j)) := by
  classical
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨-, hπ, -, hP, hM, -, -⟩ := hH
  rintro c hc hcx ⟨S, hS⟩
  have hc0v : (((vertexGroupEquivKer hv).symm c : G.D v) : π.ker) ∈ G.D v := ((vertexGroupEquivKer hv).symm c).2
  have hc0 : (((vertexGroupEquivKer hv).symm c : G.D v) : π.ker) ≠ 1 := fun h =>
    hc.1 ((vertexGroupEquivKer hv).symm.map_eq_one_iff.1 (Subtype.ext h))
  let j0 : (vertexStabilizerProj G v).ker →* π.ker := (G.D v).subtype.comp (vertexGroupEquivKer hv).symm.toMonoidHom
  have hj0 : Continuous j0 := continuous_subtype_val.comp (vertexGroupEquivKer_symm_cont hv)
  have hS0 : ∀ γ ∈ VertexStabiliser₂ G v, ∃ s ∈ S.image j0,
      ConjCyc s (MulAut.conjNormal γ (((vertexGroupEquivKer hv).symm c : G.D v) : π.ker)) := by
    intro γ hγ
    let γ' : VertexStabiliser₂ G v := ⟨γ, hγ⟩
    let c' : (vertexStabilizerProj G v).ker := ⟨γ' * c * γ'⁻¹, (vertexStabilizerProj G v).normal_ker.conj_mem c c.2 γ'⟩
    obtain ⟨s, hs, hcc⟩ := hS γ' c' rfl
    refine ⟨j0 s, Finset.mem_image_of_mem _ hs, ?_⟩
    have h1 := conjCyc_map_of_continuous₂ j0 hj0 hcc
    have e : j0 c' = MulAut.conjNormal γ (((vertexGroupEquivKer hv).symm c : G.D v) : π.ker) :=
      Subtype.ext (by rw [MulAut.conjNormal_apply]; rfl)
    rwa [e] at h1
  obtain ⟨z, hz, hcz⟩ := (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p π.ker g n α β x hP hM).1 _ hc0
  have hAB : ∀ a ∈ E1 G, ∃ b ∈ VertexStabiliser₂ G v, π a = π b := by
    intro a ha
    have h1 : π a ∈ (E1 G).map π := ⟨a, ha, rfl⟩
    rw [← hmap] at h1
    obtain ⟨b, hb, e⟩ := h1
    exact ⟨b, hb, e.symm⟩
  have hF : HasFiniteConjClassOrbit π z := finite_orbit_lift π hπ hP hM hE1 hAB hc0 hS0 hz hcz
  have hflag : ∃ b : GraphFlag k n, G.vx b = v ∧ ∃ f' ∈ G.D v,
      (((vertexGroupEquivKer hv).symm c : G.D v) : π.ker) ∈ Cyc (f' * G.y b * f'⁻¹) := by
    by_cases hzx : z ∈ Cusp x
    · obtain ⟨j, t, ht⟩ := hzx
      have h1 := grp_le_of_mem ht hcz
      obtain ⟨s, hs⟩ := hG.1.2.2 j
      have e1 := cyc_conj_eq_cyc_conj (t * s⁻¹) hs
      rw [show (t * s⁻¹) * (s * x j * s⁻¹) * (t * s⁻¹)⁻¹ = t * x j * t⁻¹ by group] at e1
      rw [← e1] at h1
      exact rig_leg hR hc0v hc0 j h1
    · obtain ⟨e, t, ht⟩ := (hN z hz hzx).1 hF
      exact rig_node hG.1 hR hc0v hc0 e (ht ▸ hcz)
  obtain ⟨b, hb, f', hf', hcf⟩ := hflag
  obtain ⟨j, t, ht, hct⟩ := cusp_D hG.1 hb hf' hcf
  apply hcx
  refine ⟨j, vertexGroupEquivKer hv ⟨t, ht⟩, ?_⟩
  have hD : IsClosed (G.D v : Set π.ker) := (hG.1.1 v).1
  have h2 : (vertexGroupEquivKer hv).symm c ∈ Cyc (⟨t, ht⟩ * G.z v j * (⟨t, ht⟩ : G.D v)⁻¹) :=
    ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hD hct
  have h3 := grp_map_mem (vertexGroupEquivKer hv).toMonoidHom (vertexGroupEquivKer_cont hv) h2
  simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.apply_symm_apply] at h3
  exact h3
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
