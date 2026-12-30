import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.CurveTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem markedIso_symm₂ {Θ : E ≃* E'} (hΘ : MkIso π π' x x' Θ) : MkIso π' π x' x Θ.symm := by
  have h1 : ∀ e : E', π (Θ.symm e) = π' e := fun e => by rw [← hΘ.2.1, MulEquiv.apply_symm_apply]
  refine ⟨as_symm_cont Θ hΘ.1, h1, fun j => ?_⟩
  obtain ⟨f, hf⟩ := hΘ.2.2 j
  refine ⟨⟨Θ.symm (f : E')⁻¹, by rw [MonoidHom.mem_ker, h1]; exact f⁻¹.2⟩, Θ.injective ?_⟩
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hf]
  group

theorem exists_graphIso_of_markedIso₃ (hF : FunAuxiliaryStatement p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g') (hN' : Nodes π' x' G'.c)
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) : ∃ φ : π.ker ≃* π'.ker, (∀ y : π.ker, (φ y : E') = Θ y) ∧
      ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ G.NatBy p G' φ (1 : ℤ_[p]ˣ) I := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hk : ∀ e : E, e ∈ π.ker ↔ Θ e ∈ π'.ker := fun e => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hΘ.2.1]
  obtain ⟨φ, hφ⟩ : ∃ φ : π.ker ≃* π'.ker, ∀ y : π.ker, (φ y : E') = Θ y := ⟨as_res Θ _ _ hk, as_res_val Θ _ _ hk⟩
  have hM : MkBy p x x' φ (1 : ℤ_[p]ˣ) := fun j => by
    obtain ⟨f, hf⟩ := hΘ.2.2 j
    obtain ⟨c, hc⟩ := exists_padicPower hH'.2.2.2.1 (x' j) 1
    refine ⟨f, ?_⟩
    have : f⁻¹ * φ (x j) * f = x' j := Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hφ, hf, Subgroup.coe_inv]; group)
    rw [this]
    exact padicPower_one_self hc
  exact ⟨φ, hφ, hF hp Γ E π g n α β x Γ E' π' g' α' β' x' k k' G G' Θ φ 1 hH hH' hG hN hG' hN' hΘ.1 hφ hM⟩

theorem markedIso_map_mem_flagFixing (hF : FunAuxiliaryStatement p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g') (hN' : Nodes π' x' G'.c)
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) {e : E} (he : e ∈ E1 G) : Θ e ∈ E1 G' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  obtain ⟨φ, hφ, I, -, f, h1, h2⟩ := exists_graphIso_of_markedIso₃ hF hp hH hG hN hH' hG' hN' Θ hΘ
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
  · rw [← cyc_conjNormal_eq_of_cyc_eq _ (cyc_eq_of_padicPower_unit h3), key, ← cyc_eq_of_padicPower_unit h3]
    have h5 := cyc_conj_eq_cyc_conj s⁻¹ (show Cyc (φ (MulAut.conjNormal a (G.y b))) = Cyc (φ (G.y b)) by
      rw [← MonoidHom.coe_coe φ, grp_cyc_map _ hφc, grp_cyc_map _ hφc, h0.2])
    rwa [inv_inv] at h5

theorem markedIso_mem_flagFixing_iff (hF : FunAuxiliaryStatement p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g') (hN' : Nodes π' x' G'.c)
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) (e : E) : e ∈ E1 G ↔ Θ e ∈ E1 G' :=
  ⟨markedIso_map_mem_flagFixing hF hp hH hG hN hH' hG' hN' Θ hΘ, fun he => by
    simpa using markedIso_map_mem_flagFixing hF hp hH' hG' hN' hH hG hN Θ.symm (markedIso_symm₂ hΘ) he⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
