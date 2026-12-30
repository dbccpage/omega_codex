import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.ActionOnGraph

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}

theorem surfaceExtension_no_cusps_of_closed {g : ℕ} {α β : Fin g → π.ker} (h : IsClosedSurfaceGroupExtension₂ p π α β) : IsClosedSurfaceGroupExtension p π α β (nl π.ker) :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, by have := h.2.2.2.1; omega, h.2.2.2.2⟩

theorem nodal_of_leglessNodalConclusion {k g : ℕ} {G : CuspidalGraphOfGroups π.ker k 0} (h : LeglessNodalConclusion p π g G) : Nod p π (nl π.ker) g G :=
  ⟨h.2.1, h.2.2.1, ⟨h.2.2.2.1, h.1⟩, h.2.2.2.2⟩
end

theorem closedVertexRigidity_of_stabilisers_of_curves (hS : Stab_Cut p) (hC : Crv_Cut p) : ClosedVertexRigidity p := by
  intro hp Γ E _ _ _ _ _ _ π g α β k G ε hH hN hε
  have H := surfaceExtension_no_cusps_of_closed hH
  have N := nodal_of_leglessNodalConclusion hN
  obtain ⟨hR, -, hA, -⟩ := hS hp Γ E π g 0 α β _ k G H N
  refine ⟨hR, fun e => ?_, hC hS hp Γ E π g 0 α β _ k G ε H N hε⟩
  obtain ⟨u, I, -, hI, hχ, -⟩ := hA e
  refine ⟨u, I, hI, hχ, fun u' I' hI' => ?_⟩
  obtain ⟨f, f1, f2⟩ := hI
  obtain ⟨f', f1', f2'⟩ := hI'
  let b : GraphFlag k 0 := Sum.inl (⟨0, hN.1⟩, true)
  obtain ⟨d, hd, h⟩ := f2 b
  obtain ⟨d', hd', h'⟩ := f2' b
  obtain ⟨e1, e2⟩ := st_V_uniq hR.1 (f1 (G.vx b)) (f1' (G.vx b))
  have hv : G.vx (I'.τ b) = G.vx (I.τ b) := by rw [I.hvx, I'.hvx, e1]
  have hm : (f (G.vx b) * d)⁻¹ * (f' (G.vx b) * d') ∈ G.D (G.vx (I.τ b)) := by
    rw [I.hvx, show (f (G.vx b) * d)⁻¹ * (f' (G.vx b) * d') = d⁻¹ * ((f (G.vx b))⁻¹ * f' (G.vx b)) * d' by group]
    exact mul_mem (mul_mem (inv_mem hd) (e1 ▸ e2)) (e1 ▸ hd')
  have h1 := UniformWeights₂.conj_mem_cyc_conj_of_mem₂ ((f (G.vx b) * d)⁻¹ * (f' (G.vx b) * d'))⁻¹
    ((procyclic_eq_of_profinitePow_unit h).ge (CuspGroups₂.grp_self _))
  rw [show ∀ s s' w : π.ker, (s⁻¹ * s')⁻¹ * (s⁻¹ * w * s) * (s⁻¹ * s')⁻¹⁻¹ = s'⁻¹ * w * s' from
    fun s s' w => by group, inv_inv] at h1
  have h2 := (st_flag hR hv hm (CuspGroups₂.grp_le_of_mem (profinitePow_mem_procyclic h') h1)).1
  rw [h2] at h'
  exact (st_exp_uniq N.1 hR (procyclic_eq_of_profinitePow_unit h) h h').symm

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
