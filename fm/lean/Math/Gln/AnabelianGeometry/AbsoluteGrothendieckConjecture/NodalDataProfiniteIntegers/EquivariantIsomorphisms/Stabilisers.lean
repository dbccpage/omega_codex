import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.Main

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

theorem vertex_flag_stabilizer_properties (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G) : IsRigidProfiniteGraph G ∧
    (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I ∧
      (e ∈ E1 G ↔ I.τ = Equiv.refl _)) ∧
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧ π.ker ≤ E1 G ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    (∀ b : GraphFlag k n, IsClosed (St G b : Set E) ∧ St G b ≤ VertexStabiliser₂ G (G.vx b) ∧ (St G b).map π = (E1 G).map π ∧
      St G b ⊓ π.ker = (Cyc (G.y b)).map π.ker.subtype ∧ ProfinitePowInjective (G.y b) ∧
      (∀ γ ∈ St G b, PwA (G.y b) (chF π γ) (MulAut.conjNormal γ (G.y b))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx b), ∃ d ∈ G.D (G.vx b), ((d : π.ker) : E)⁻¹ * γ ∈ St G b) ∧
    ∀ (b1 b2 : GraphFlag k n) (t : π.ker), Edge G b1 b2 t → t * G.y b2 * t⁻¹ * G.y b1 = 1 ∧
      ∀ γ : E, γ ∈ St G b1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2 :=
  have S := hS hp Γ E π g n α β x k G
    ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1⟩ hN
  ⟨S.1, S.2.2⟩

theorem exists_flag_at_vertex₄ (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G) (v : Fin (G.r + 1)) :
    ∃ b : GraphFlag k n, G.vx b = v :=
  have S := (hS hp Γ E π g n α β x k G
    ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1⟩ hN).2.1 v
  ⟨_, (G.ev v ⟨0, S⟩).2⟩

theorem chF_eq {γ γ' : E} (h : π γ' = π γ) : chF π γ' = chF π γ := by
  unfold chF
  rw [h]

theorem chF_ker (d : π.ker) : chF π (d : E) = 1 := by
  unfold chF
  rw [show π d = 1 from d.2, OneMemClass.coe_one, profiniteCyclotomicChar_one]

theorem mem_procyclic_flag_of_conj_eq (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G) (b : GraphFlag k n) {c : π.ker}
    (hc : Cyc (c * G.y b * c⁻¹) = Cyc (G.y b)) : c ∈ Cyc (G.y b) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have S := vertex_flag_stabilizer_properties hS hp hH hN
  have h1 : (c : E) ∈ St G b ⊓ π.ker := ⟨⟨S.2.2.2.2.1 c.2, (as_NE_cyc _ _).2 hc⟩, c.2⟩
  rw [(S.2.2.2.2.2.2.1 b).2.2.2.1] at h1
  obtain ⟨d, hd, e⟩ := h1
  exact (Subtype.ext e : d = c) ▸ hd

theorem flagStabilizer_centralizer_trivial (hS : Stab_Cut p) (h0 : H0_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hN : Nod p π x g G)
    (b : GraphFlag k n) {j : π.ker} (hj : ∀ γ ∈ St G b, (j : E) * γ = γ * j) : j = 1 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have S0 := vertex_flag_stabilizer_properties hS hp hH hN
  have S := S0.2.2.2.2.2.2.1 b
  have hy : (G.y b : E) ∈ St G b :=
    (Subgroup.mem_inf.1 (S.2.2.2.1.symm ▸ ⟨G.y b, grp_self _, rfl⟩ : _ ∈ St G b ⊓ π.ker)).1
  have h1 : j * G.y b * j⁻¹ = G.y b := Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hj _ hy, Subgroup.coe_inv, mul_inv_cancel_right])
  obtain ⟨m, hm⟩ := exists_profinitePow_of_mem_procyclic (mem_procyclic_flag_of_conj_eq hS hp hH hN b (by rw [h1]))
  have ho : IsOpen (((E1 G).map π : Subgroup Γ) : Set Γ) := by
    have : (E1 G).FiniteIndex := by
      have := Subgroup.quotient_finite_of_isOpen _ S0.2.2.1
      exact Subgroup.finiteIndex_of_finite_quotient
    have : ((E1 G).map π).FiniteIndex :=
      ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := E1 G)
        (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd _ hH.2.2.1))⟩
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex (G := Γ) ((E1 G).map π) ?_
    rw [Subgroup.coe_map]
    exact ((Subgroup.isClosed_of_isOpen _ S0.2.2.1).isCompact.image hH.2.1).isClosed
  have h5 : m = 0 := by
    refine h0 (((E1 G).map π).map Γ.subtype) m (hH.1.isOpenMap_subtype_val _ ho) ?_
    rw [← S.2.2.1]
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    have h2 := profinitePow_map ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ) hm
    have h3 : ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) j = j := Subtype.ext (by
      change γ * (j : E) * γ⁻¹ = j
      rw [← hj γ hγ, mul_inv_cancel_right])
    rw [h3] at h2
    have h4 := S.2.2.2.2.1 _ _ _ (profinitePow_trans (S.2.2.2.2.2.1 γ hγ) h2) hm
    change (chF π γ - 1) * m = 0
    rw [sub_mul, h4, one_mul, sub_self]
  exact eq_one_of_profinitePow_zero (h5 ▸ hm)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
