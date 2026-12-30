import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.ActionOnCurves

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
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem exists_graphIso_of_markedIso₂ (hF : FunAuxiliaryStatement p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g G)
    (hN : Can p π x G) (hH' : MarkedSurfaceExtensionHypotheses p π' α' β' x') (hG' : Nod p π' x' g' G') (hN' : Can p π' x' G')
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) : ∃ φ : π.ker ≃* π'.ker, (∀ y : π.ker, (φ y : E') = Θ y) ∧
      ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ PreservesVertexGroupsAndFlagPowers G G' φ (1 : ProfiniteInt₂ˣ) I := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hk : ∀ e : E, e ∈ π.ker ↔ Θ e ∈ π'.ker := fun e => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hΘ.2.1]
  obtain ⟨φ, hφ⟩ : ∃ φ : π.ker ≃* π'.ker, ∀ y : π.ker, (φ y : E') = Θ y := ⟨as_res Θ _ _ hk, as_res_val Θ _ _ hk⟩
  have hM : MkA x x' φ (1 : ProfiniteInt₂ˣ) := fun j => by
    obtain ⟨f, hf⟩ := hΘ.2.2 j
    refine ⟨f, ?_⟩
    have : f⁻¹ * φ (x j) * f = x' j := Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hφ, hf, Subgroup.coe_inv]; group)
    rw [this]
    exact profinitePow_one_self _
  exact ⟨φ, hφ, hF hp Γ E π g n α β x Γ E' π' g' α' β' x' k k' G G' Θ φ 1 hH hH' hG hN hG' hN' hΘ.1 hφ hM⟩

theorem markedIso_mem_graphFixing (hF : FunAuxiliaryStatement p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g G)
    (hN : Can p π x G) (hH' : MarkedSurfaceExtensionHypotheses p π' α' β' x') (hG' : Nod p π' x' g' G') (hN' : Can p π' x' G')
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) {e : E} (he : e ∈ E1 G) : Θ e ∈ E1 G' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  obtain ⟨φ, hφ, I, -, f, h1, h2⟩ := exists_graphIso_of_markedIso₂ hF hp hH hG hN hH' hG' hN' Θ hΘ
  have hφc := as_cont Θ φ hΘ.1 hφ
  rw [as_E1, I.τ.surjective.forall]
  intro b
  obtain ⟨a, ha, h0⟩ := (as_E1 e).1 he b
  obtain ⟨d, hd, h3⟩ := h2 b
  obtain ⟨s, hs⟩ : ∃ s : π'.ker, s = f (G.vx b) * d := ⟨_, rfl⟩
  rw [← hs] at h3
  have q : π' s = 1 := s.2
  have h4 : ∀ w : π.ker, w ∈ G.D (G.vx b) ↔ s⁻¹ * φ w * s ∈ G'.D (G'.vx (I.τ b)) := fun w => by
    rw [h1, I.hvx, hs, show (f (G.vx b) * d)⁻¹ * φ w * (f (G.vx b) * d) =
      d⁻¹ * ((f (G.vx b))⁻¹ * φ w * f (G.vx b)) * d by group,
      Subgroup.mul_mem_cancel_right _ hd, Subgroup.mul_mem_cancel_left _ (inv_mem hd)]
  have key : ∀ w : π.ker, MulAut.conjNormal ((s : E')⁻¹ * Θ a * s) (s⁻¹ * φ w * s) =
      s⁻¹ * φ (MulAut.conjNormal a w) * s := fun w => Subtype.ext (by
    simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv, hφ]
    rw [map_mul, map_mul, map_inv]
    group)
  refine ⟨(s : E')⁻¹ * Θ a * s, ?_, fun w => ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, q, hΘ.2.1, hΘ.2.1, ha, inv_one, one_mul, mul_one]
  · obtain ⟨w0, h5⟩ := φ.surjective (s * w * s⁻¹)
    rw [show w = s⁻¹ * φ w0 * s by rw [h5]; group, key, ← h4, ← h4]
    exact h0.1 w0
  · rw [← cyc_conjNormal_eq_of_cyc_eq _ (procyclic_eq_of_profinitePow_unit h3), key, ← procyclic_eq_of_profinitePow_unit h3]
    have h5 := cyc_conj_eq_cyc_conj s⁻¹ (show Cyc (φ (MulAut.conjNormal a (G.y b))) = Cyc (φ (G.y b)) by
      rw [← MonoidHom.coe_coe φ, grp_cyc_map _ hφc, grp_cyc_map _ hφc, h0.2])
    rwa [inv_inv] at h5

theorem mem_graphFixing_iff_markedIso (hF : FunAuxiliaryStatement p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g G)
    (hN : Can p π x G) (hH' : MarkedSurfaceExtensionHypotheses p π' α' β' x') (hG' : Nod p π' x' g' G') (hN' : Can p π' x' G')
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) (e : E) : e ∈ E1 G ↔ Θ e ∈ E1 G' :=
  ⟨markedIso_mem_graphFixing hF hp hH hG hN hH' hG' hN' Θ hΘ, fun he => by
    simpa using markedIso_mem_graphFixing hF hp hH' hG' hN' hH hG hN Θ.symm (markedIso_symm₂ hΘ) he⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
