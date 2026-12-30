import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.ConstantClassGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.GaussFieldAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.TwistedAction

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Grp
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane

noncomputable section

theorem gr_of_atEveryPrime (p : ℕ) [Fact p.Prime] : TateBoundNoTwistedInvariantsAtEveryPrime p → LeafBasePropertiesAtEveryPrime p → Onp_Cut_atEveryPrime p → Ona_Cut_atEveryPrime p → Grp_Cut_atEveryPrime p := by
  intro hTf hBp _ _ hFun hInd _ _ hCL1 X M z s x hCl heta W hW
  classical
  have := s.S.G_compact
  have b : s.BaseProperties ⊤ := hBp hFun hInd X M z s ⊤ (by simp) le_top
  obtain ⟨-, -, -, ⟨XX, hXX⟩, -, -, -, ⟨U, hU, hUm⟩, hcls⟩ := hCL1 X M z
  obtain ⟨-, -, -, hfix, -⟩ := hcls x hCl
  let St := gr_stab_atEveryPrime b (s.φ x)
  let GU : Subgroup s.Γ := (U ⊓ W).comap s.O.res
  have hGU : IsOpen (GU : Set s.Γ) := by
    rw [Subgroup.coe_comap, Subgroup.coe_inf]
    exact (hU.1.inter hW).preimage s.O.res_cont
  have hDe : ∀ τ ∈ s.S.De, τ ∈ St → τ • s.φ x = s.φ x := by
    intro τ hτ hS
    obtain ⟨e, he⟩ := gr_aut_atEveryPrime s τ
    have hed := mem_isometricAutFixing_of_mem_geometric_atEveryPrime s τ hτ e he
    obtain ⟨a, ha⟩ := hS
    rw [twistedAction_eq_smul_of_mem_geometric_atEveryPrime b hτ] at ha
    have h1 : e x = x + z.β a := s.φ.injective (by rw [he, map_add, ← gr_sβ_atEveryPrime, ha]; ring)
    have h2 := hfix heta ⟨e, hed⟩ ⟨a, h1⟩
    rw [← he]
    exact congrArg s.φ h2
  have hcl : ∀ σ ∈ GU, ∃ x0 ∈ XX, ∃ a, gr_nu_atEveryPrime s σ (s.φ x) = s.φ x0 + s.β a := by
    intro σ hσ
    have hσ' := Subgroup.mem_inf.mp (Subgroup.mem_comap.mp hσ)
    obtain ⟨e, he⟩ := gr_aut_atEveryPrime s σ
    have hm := hUm e (s.O.res σ) hσ'.1 (aut_liesOver_restriction_atEveryPrime s σ e he) x
    have hc : z.RepresentsMarkedClass (z.G.io (chi p ((s.O.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * e x) := by
      unfold PtAtEveryPrime.RepresentsMarkedClass
      rw [hm]
      exact hCl
    obtain ⟨x0, hx0, a, ha⟩ := hXX.2.2 _ hc
    refine ⟨x0, hx0, a, ?_⟩
    rw [gr_sβ_atEveryPrime, ← map_add, ← ha, map_mul, base_embedding_cyclotomic_atEveryPrime, he]
    rfl
  have huniq : ∀ x0 ∈ XX, ∀ x1 ∈ XX, ∀ a a1 : M.B, s.φ x0 + s.β a = s.φ x1 + s.β a1 → x0 = x1 := by
    intro x0 h0 x1 h1 a a1 h
    refine hXX.2.1 x0 h0 x1 h1 ⟨a - a1, s.φ.injective ?_⟩
    rw [map_add, ← gr_sβ_atEveryPrime, gr_β_sub_atEveryPrime b]
    linear_combination (-1 : s.G.CC) * h
  let g : s.Γ → Option XX := fun σ =>
    if h : ∃ x0 ∈ XX, ∃ a, gr_nu_atEveryPrime s σ (s.φ x) = s.φ x0 + s.β a then some ⟨h.choose, h.choose_spec.1⟩ else none
  have hgv : ∀ σ, ∀ x0 (h0 : x0 ∈ XX), ∀ a, gr_nu_atEveryPrime s σ (s.φ x) = s.φ x0 + s.β a → g σ = some ⟨x0, h0⟩ := by
    intro σ x0 h0 a ha
    have h : ∃ x0 ∈ XX, ∃ a, gr_nu_atEveryPrime s σ (s.φ x) = s.φ x0 + s.β a := ⟨x0, h0, a, ha⟩
    dsimp only [g]
    rw [dif_pos h]
    exact congrArg some (Subtype.ext
      (huniq _ h.choose_spec.1 x0 h0 _ a (h.choose_spec.2.choose_spec.symm.trans ha)))
  have hg : ∀ σ ∈ GU, ∀ τ ∈ GU, g σ = g τ ↔ σ⁻¹ * τ ∈ St ⊓ GU := by
    intro σ hσ τ hτ
    obtain ⟨x0, h0, a, ha⟩ := hcl σ hσ
    obtain ⟨x1, h1, a1, ha1⟩ := hcl τ hτ
    rw [hgv σ x0 h0 a ha, hgv τ x1 h1 a1 ha1, Subgroup.mem_inf]
    constructor
    · intro he
      have hx : x0 = x1 := congrArg Subtype.val (Option.some_injective _ he)
      subst hx
      refine ⟨⟨s.actB σ⁻¹ (a1 - a), ?_⟩, GU.mul_mem (GU.inv_mem hσ) hτ⟩
      show s.β (s.actB σ⁻¹ (a1 - a)) = gr_nu_atEveryPrime s (σ⁻¹ * τ) (s.φ x) - s.φ x
      have h2 : gr_nu_atEveryPrime s τ (s.φ x) = gr_nu_atEveryPrime s σ (s.φ x) + s.β (a1 - a) := by
        rw [ha, ha1, gr_β_sub_atEveryPrime b]; ring
      rw [gr_nu_mul_atEveryPrime b, h2, gr_nu_add_atEveryPrime b, gr_nu_inv_atEveryPrime b, gr_nu_β_atEveryPrime b]
      ring
    · rintro ⟨⟨c, hc⟩, -⟩
      have h3 : gr_nu_atEveryPrime s (σ⁻¹ * τ) (s.φ x) = s.φ x + s.β c := by rw [hc]; ring
      have h4 : gr_nu_atEveryPrime s τ (s.φ x) = gr_nu_atEveryPrime s σ (gr_nu_atEveryPrime s (σ⁻¹ * τ) (s.φ x)) := by
        rw [← gr_nu_mul_atEveryPrime b, mul_inv_cancel_left]
      have h2 : gr_nu_atEveryPrime s τ (s.φ x) = s.φ x0 + s.β (a + s.actB σ c) := by
        rw [h4, h3, gr_nu_add_atEveryPrime b, gr_nu_β_atEveryPrime b, ha, gr_β_add_atEveryPrime b]; ring
      exact congrArg some (Subtype.ext (huniq x0 h0 x1 h1 _ _ (h2.symm.trans ha1)))
  have hGUc : IsClosed (GU : Set s.Γ) := Subgroup.isClosed_of_isOpen GU hGU
  have hHc : IsClosed ((St ⊓ GU : Subgroup s.Γ) : Set s.Γ) := by
    rw [Subgroup.coe_inf]
    exact (gr_stab_closed_atEveryPrime b _).inter hGUc
  have hHo : IsOpen ((St ⊓ GU : Subgroup s.Γ) : Set s.Γ) := gr_open (St ⊓ GU) GU hGU hHc inf_le_right g hg
  have hDeSt : ∀ δ ∈ s.S.De, δ • s.φ x = s.φ x := by
    intro δ hδ
    let N : Subgroup s.Γ := (St ⊓ GU) ⊓ (St ⊓ GU).comap (MulAut.conj δ⁻¹).toMonoidHom
    have hN2 : IsOpen (((St ⊓ GU).comap (MulAut.conj δ⁻¹).toMonoidHom : Subgroup s.Γ) : Set s.Γ) := by
      rw [Subgroup.coe_comap]
      exact hHo.preimage (IsTopologicalGroup.continuous_conj δ⁻¹)
    have hN : IsOpen (N : Set s.Γ) := by
      rw [Subgroup.coe_inf]
      exact hHo.inter hN2
    apply sub_eq_zero.mp
    refine (hTf X M z s N hN).2 _ fun σ hσ => ?_
    obtain ⟨hσH, hσ'⟩ := Subgroup.mem_inf.mp hσ
    rw [Subgroup.mem_comap] at hσ'
    have hσ'' : δ⁻¹ * σ * δ ∈ St ⊓ GU := by simpa [MulAut.conj_apply] using hσ'
    have hτDe : σ⁻¹ * (δ⁻¹ * σ * δ) ∈ s.S.De := commutator_mem_geometric_atEveryPrime hδ
    have hτSt : σ⁻¹ * (δ⁻¹ * σ * δ) ∈ St :=
      St.mul_mem (St.inv_mem (Subgroup.mem_inf.mp hσH).1) (Subgroup.mem_inf.mp hσ'').1
    have hfx := hDe _ hτDe hτSt
    have e1 : gr_nu_atEveryPrime s (δ⁻¹ * σ * δ) (s.φ x) = gr_nu_atEveryPrime s σ (s.φ x) := by
      have he : δ⁻¹ * σ * δ = σ * (σ⁻¹ * (δ⁻¹ * σ * δ)) := by group
      rw [he, gr_nu_mul_atEveryPrime b, twistedAction_eq_smul_of_mem_geometric_atEveryPrime b hτDe, hfx]
    have e2 : gr_nu_atEveryPrime s σ (δ • s.φ x) = δ • gr_nu_atEveryPrime s (δ⁻¹ * σ * δ) (s.φ x) := by
      rw [← twistedAction_eq_smul_of_mem_geometric_atEveryPrime b hδ, ← twistedAction_eq_smul_of_mem_geometric_atEveryPrime b hδ, ← gr_nu_mul_atEveryPrime b, ← gr_nu_mul_atEveryPrime b]
      congr 1
      group
    obtain ⟨a, ha⟩ := (Subgroup.mem_inf.mp hσH).1
    have e3 : gr_nu_atEveryPrime s σ (s.φ x) = s.φ x + s.β a := by rw [ha]; ring
    have hβ : δ • s.β a = s.β a := hδ (s.β a) (by rw [s.hF]; exact b.β_F a)
    change gr_nu_atEveryPrime s σ (δ • s.φ x - s.φ x) = _
    rw [gr_nu_sub_atEveryPrime b, e2, e1, e3, smul_add, hβ]
    ring
  have hDeH : s.S.De ≤ St ⊓ GU := by
    intro δ hδ
    refine Subgroup.mem_inf.mpr ⟨⟨0, ?_⟩, ?_⟩
    · show s.β 0 = gr_nu_atEveryPrime s δ (s.φ x) - s.φ x
      rw [gr_β_zero_atEveryPrime b, twistedAction_eq_smul_of_mem_geometric_atEveryPrime b hδ, hDeSt δ hδ, sub_self]
    · show s.O.res δ ∈ U ⊓ W
      rw [(b.Chi_act_trivial_on_De δ hδ).2.2]
      exact (U ⊓ W).one_mem
  have hxF : s.φ x ∈ s.G.FF := b.Mem_field_of_fixed _ (fun σ hσ => hDeSt σ (Subgroup.mem_subgroupOf.mp hσ))
  let κ : s.Γ → M.B := fun σ =>
    if h : ∃ a, s.β a = gr_nu_atEveryPrime s σ (s.φ x) - s.φ x then h.choose else 0
  have hκ : ∀ σ ∈ St, s.β (κ σ) = gr_nu_atEveryPrime s σ (s.φ x) - s.φ x := by
    intro σ h
    have h' : ∃ a, s.β a = gr_nu_atEveryPrime s σ (s.φ x) - s.φ x := h
    dsimp only [κ]
    rw [dif_pos h']
    exact h'.choose_spec
  refine ⟨St ⊓ GU, κ, hHo, hDeH, fun σ hσ => ?_, hxF, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · exact (Subgroup.mem_inf.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hσ).2)).2
  · exact hκ σ (Subgroup.mem_inf.mp hσ).1
  · apply gr_β_inj_atEveryPrime b
    rw [gr_β_zero_atEveryPrime b, hκ σ (Subgroup.mem_inf.mp (hDeH hσ)).1, twistedAction_eq_smul_of_mem_geometric_atEveryPrime b hσ, hDeSt σ hσ, sub_self]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Grp

end
