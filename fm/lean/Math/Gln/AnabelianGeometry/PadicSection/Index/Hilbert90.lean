import Gln.AnabelianGeometry.PadicSection.Index.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.CurvePicardCorrespondences

private theorem exists_coboundary_of_fixer {G L A : Type} [Group G] [Field L] [Monoid A]
    (ρ : G →* RingAut L) (i : A →* L) (H : Subgroup G) [Finite (G ⧸ H)]
    (hH : ∀ γ, γ ∈ H ↔ ∀ a, ρ γ (i a) = i a) (c : G → L) (h1 : ∀ γ ∈ H, c γ = 1)
    (h0 : ∀ γ, c γ ≠ 0) (h : ∀ γ δ, c (γ * δ) = c γ * ρ γ (c δ)) :
    ∃ u ≠ 0, ∀ γ, ρ γ u = c γ * u := by
  have := Fintype.ofFinite (G ⧸ H)
  have hmul (γ δ : G) (x : L) : ρ (γ * δ) x = ρ γ (ρ δ x) := by rw [map_mul ρ]; rfl
  let χ (q : G ⧸ H) : A →* L := (ρ q.out).toRingHom.toMonoidHom.comp i
  have hχ : Function.Injective χ := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ((hH _).2 fun a => (ρ q.out).injective ?_)
    rw [← hmul, mul_inv_cancel_left]
    exact (DFunLike.congr_fun e a).symm
  obtain ⟨a, ha⟩ : ∃ a, ∑ q : G ⧸ H, c q.out * ρ q.out (i a) ≠ 0 := by
    by_contra! hz
    refine h0 _ (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom A L).comp χ hχ)
      (fun q => c q.out) (funext fun a => ?_) (1 : G))
    rw [Finset.sum_apply]
    exact hz a
  refine ⟨_, inv_ne_zero ha, fun γ => ?_⟩
  have key : c γ * ρ γ (∑ q : G ⧸ H, c q.out * ρ q.out (i a)) =
      ∑ q : G ⧸ H, c q.out * ρ q.out (i a) := by
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_bijective _ (MulAction.bijective γ) _ _ fun q => ?_
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul H (γ * q.out)
    rw [← MulAction.Quotient.mk_smul_out H γ q, smul_eq_mul, hδ, h, h1 δ δ.2, map_one, mul_one, hmul,
      (hH δ).1 δ.2, hmul, h, map_mul, mul_assoc]
  conv_rhs => rw [← key, mul_inv, mul_inv_cancel_left₀ (h0 γ)]
  exact map_inv₀ _ _

theorem GaloisModel.hilbert90 {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y)
    (c : M.Γ → Y.F) (hc : IsLocallyConstant c) (h0 : ∀ γ, c γ ≠ 0)
    (h : ∀ γ δ, c (γ * δ) = c γ * M.ρ γ (c δ)) : ∃ u ≠ 0, ∀ γ, M.ρ γ u = c γ * u := by
  have h1 : c 1 = 1 := by
    have := h 1 1
    rw [mul_one, map_one M.ρ] at this
    exact (mul_eq_left₀ (h0 1)).1 this.symm
  obtain ⟨U, hU, hUc⟩ := (mem_nhds_induced Subtype.val _ _).1 ((hc.isOpen_fiber 1).mem_nhds h1)
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) U).1 hU
  have := Subgroup.quotient_finite_of_isOpen' M.Γ (E.fixingSubgroup.subgroupOf M.Γ) M.isOpen
    (E.fixingSubgroup_isOpen.preimage continuous_subtype_val)
  refine exists_coboundary_of_fixer M.ρ
    ((algebraMap (PadicAlgCl p) Y.F).comp (algebraMap E (PadicAlgCl p))).toMonoidHom
    (E.fixingSubgroup.subgroupOf M.Γ) (fun γ => ?_) c (fun γ hγ => hUc (hE hγ)) h0 h
  simp [Subgroup.mem_subgroupOf, M.map_algebraMap]

end MainClauses.AnabelianReciprocity.PadicSection.Index
