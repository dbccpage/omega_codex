import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.EquivariantIsomorphisms.InnerMaps

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → (⊤ : Subgroup π'.ker)}
  {G' : CuspidalGraphOfGroups π'.ker k' 0} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem exists_global_conj_lift (hS : Stab_Cut p) (hL : Lim_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hk : π.ker ≤ E1 G) (Ψ : E1 G ≃* E1 G') (hΨ : Continuous Ψ) (hπ : ∀ e : E1 G, π' (Ψ e) = π e) (s : E)
    (hl : ∀ v : Fin (G.r + 1), ∃ y : E', π' y = π s ∧ ∀ γ γ1 : E1 G, (γ : E) ∈ VertexStabiliser₂ G v →
      (γ1 : E) = s * γ * s⁻¹ → (Ψ γ1 : E') = y * Ψ γ * y⁻¹) :
    ∃ y : E', π' y = π s ∧ ∀ a : π.ker, (Ψ (Subgroup.inclusion hk (MulAut.conjNormal s a)) : E') =
      y * Ψ (Subgroup.inclusion hk a) * y⁻¹ := by
  have S := hS hp Γ E π g α β k G hH hG hN
  have S' := hS hp Γ E' π' g' α' β' k' G' hH' hG' hN'
  have hn := S.2.2.2.1
  have hn' := S'.2.2.2.1
  have hk' := S'.2.2.2.2.1
  have : CompactSpace (E1 G) := isCompact_iff_compactSpace.1 ((E1 G).isClosed_of_isOpen S.2.2.1).isCompact
  have : CompactSpace (E1 G') := isCompact_iff_compactSpace.1 ((E1 G').isClosed_of_isOpen S'.2.2.1).isCompact
  clear S S'
  obtain ⟨y0, hy0⟩ := hH'.2.2.1 (π s)
  obtain ⟨L, hLc, hLv⟩ : ∃ L : E1 G →* E1 G, Continuous L ∧ ∀ e : E1 G,
      (Ψ (L e) : E') = y0⁻¹ * Ψ (MulAut.conjNormal s e) * y0 := by
    refine ⟨((((MulAut.conjNormal s : MulAut (E1 G)).trans Ψ).trans
      (MulAut.conjNormal y0⁻¹ : MulAut (E1 G'))).trans Ψ.symm).toMonoidHom, ?_, fun e => ?_⟩
    · have c1 : Continuous (MulAut.conjNormal s : MulAut (E1 G)) :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      have c2 : Continuous (MulAut.conjNormal y0⁻¹ : MulAut (E1 G')) :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      exact (as_symm_cont Ψ hΨ).comp (c2.comp (hΨ.comp c1))
    · simp [MulAut.conjNormal_apply]
  have back : ∀ (f : π.ker) (e : E1 G), ((L e : E) = f * e * (f : E)⁻¹) ↔
      (Ψ (L e) : E') = Ψ (Subgroup.inclusion hk f) * Ψ e * (Ψ (Subgroup.inclusion hk f) : E')⁻¹ := fun f e => by
    have e1 : (Ψ (Subgroup.inclusion hk f) : E') * Ψ e * (Ψ (Subgroup.inclusion hk f) : E')⁻¹ =
        (Ψ (Subgroup.inclusion hk f * e * (Subgroup.inclusion hk f)⁻¹) : E') := by
      rw [map_mul Ψ, map_mul Ψ, map_inv Ψ, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e1]
    exact ⟨fun h0 => congrArg (fun a : E1 G => (Ψ a : E')) (Subtype.ext h0),
      fun h0 => congrArg Subtype.val (Ψ.injective (Subtype.ext h0))⟩
  obtain ⟨f, hf⟩ := inner_on_ker_of_inner_on_stabilisers hS hL hp hH hG hN hk ((E1 G).subtype.comp L) (continuous_subtype_val.comp hLc)
    (fun e => by
      change π (L e) = _
      rw [← hπ, hLv, map_mul, map_mul, map_inv, hπ, hy0, MulAut.conjNormal_apply, map_mul, map_mul, map_inv]
      group) fun v => by
      obtain ⟨y, h1, h2⟩ := hl v
      have h3 : y0⁻¹ * y ∈ π'.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hy0, inv_mul_cancel]
      obtain ⟨c, hc⟩ := Ψ.surjective ⟨_, hk' h3⟩
      have h4 : (c : E) ∈ π.ker := by rw [MonoidHom.mem_ker, ← hπ, hc]; exact h3
      refine ⟨⟨c, h4⟩, fun γ hγ => (back ⟨c, h4⟩ γ).2 ?_⟩
      rw [hLv, h2 γ _ hγ (MulAut.conjNormal_apply _ _), show Subgroup.inclusion hk ⟨c, h4⟩ = c from rfl, hc]
      change _ = y0⁻¹ * y * _ * (y0⁻¹ * y)⁻¹
      group
  refine ⟨y0 * Ψ (Subgroup.inclusion hk f), ?_, fun a => ?_⟩
  · rw [map_mul, hπ, hy0, show π (Subgroup.inclusion hk f) = 1 from f.2, mul_one]
  · have h1 := (back f _).1 (hf a)
    rw [hLv, show MulAut.conjNormal s (Subgroup.inclusion hk a) = Subgroup.inclusion hk (MulAut.conjNormal s a)
      from rfl] at h1
    calc _ = y0 * (y0⁻¹ * Ψ (Subgroup.inclusion hk (MulAut.conjNormal s a)) * y0) * y0⁻¹ := by group
      _ = _ := by rw [h1]; group

end
end AbsoluteGrothendieck.NodalSurfaceGroup
