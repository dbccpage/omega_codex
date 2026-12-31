import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.BasisActionContinuous

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open Topology Filter
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem continuous_action_of_basis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {r : ℕ} {b : Fin r → F} (hF : Fre l b) {G : Type} [TopologicalSpace G]
    (ρ₁ : G → ScalarAutGroup l F) (hΦ : Continuous fun σ : G => fun c : Fin r => (ρ₁ σ).1.1 (b c)) :
    Continuous fun s : G × F => (ρ₁ s.1).1.1 s.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨σ₀, y₀⟩
  have key : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
      ∀ᶠ s in 𝓝 (σ₀, y₀), ((ρ₁ σ₀).1.1 y₀)⁻¹ * (ρ₁ s.1).1.1 s.2 ∈ N := by
    intro N hN hNo
    haveI := hN
    obtain ⟨hfin, hpP, hlc⟩ := quotient_finite_isPGroup hF.1 N hNo
    haveI := hfin
    have hS : IsOpen {x : Fin r → F | ∀ c, x c * ((ρ₁ σ₀).1.1 (b c))⁻¹ ∈ N} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun c => hNo.preimage ((continuous_apply c).mul continuous_const)
    have h1 : ∀ᶠ σ in 𝓝 σ₀, ∀ c, (ρ₁ σ).1.1 (b c) * ((ρ₁ σ₀).1.1 (b c))⁻¹ ∈ N :=
      (hΦ.tendsto σ₀).eventually (hS.mem_nhds fun c => by rw [mul_inv_cancel]; exact N.one_mem)
    have h2 : ∀ᶠ y in 𝓝 y₀, ((ρ₁ σ₀).1.1 y₀)⁻¹ * (ρ₁ σ₀).1.1 y ∈ N := by
      have hc : Continuous fun y => ((ρ₁ σ₀).1.1 y₀)⁻¹ * (ρ₁ σ₀).1.1 y :=
        continuous_const.mul (scalarAut_continuous (ρ₁ σ₀))
      have h0 : ((ρ₁ σ₀).1.1 y₀)⁻¹ * (ρ₁ σ₀).1.1 y₀ ∈ N := by rw [inv_mul_cancel]; exact N.one_mem
      exact (hc.tendsto y₀).eventually (hNo.mem_nhds h0)
    rw [nhds_prod_eq]
    filter_upwards [h1.prod_mk h2] with s hs
    obtain ⟨hs1, hs2⟩ := hs
    have heq : (QuotientGroup.mk' N).comp (ρ₁ s.1).1.1.toMonoidHom =
        (QuotientGroup.mk' N).comp (ρ₁ σ₀).1.1.toMonoidHom := by
      obtain ⟨t, -, hu⟩ := hF.2 (F ⧸ N) hpP (fun c => ((ρ₁ σ₀).1.1 (b c) : F ⧸ N))
      have lc1 : IsLocallyConstant ((QuotientGroup.mk' N).comp (ρ₁ s.1).1.1.toMonoidHom) :=
        IsLocallyConstant.comp_continuous (g := QuotientGroup.mk' N) (f := (ρ₁ s.1).1.1) hlc (scalarAut_continuous _)
      have lc0 : IsLocallyConstant ((QuotientGroup.mk' N).comp (ρ₁ σ₀).1.1.toMonoidHom) :=
        IsLocallyConstant.comp_continuous (g := QuotientGroup.mk' N) (f := (ρ₁ σ₀).1.1) hlc (scalarAut_continuous _)
      rw [hu ((QuotientGroup.mk' N).comp (ρ₁ s.1).1.1.toMonoidHom) ⟨lc1, fun c => ?_⟩,
        hu ((QuotientGroup.mk' N).comp (ρ₁ σ₀).1.1.toMonoidHom) ⟨lc0, fun c => rfl⟩]
      show ((ρ₁ s.1).1.1 (b c) : F ⧸ N) = ((ρ₁ σ₀).1.1 (b c) : F ⧸ N)
      have := N.inv_mem (hs1 c)
      rw [mul_inv_rev, inv_inv] at this
      exact QuotientGroup.eq.2 (hN.mem_comm this)
    have hq : ((ρ₁ s.1).1.1 s.2 : F ⧸ N) = ((ρ₁ σ₀).1.1 s.2 : F ⧸ N) := DFunLike.congr_fun heq s.2
    have h3 := QuotientGroup.eq.1 hq
    have e : ((ρ₁ σ₀).1.1 y₀)⁻¹ * (ρ₁ s.1).1.1 s.2 = (((ρ₁ σ₀).1.1 y₀)⁻¹ * (ρ₁ σ₀).1.1 s.2) *
        (((ρ₁ s.1).1.1 s.2)⁻¹ * (ρ₁ σ₀).1.1 s.2)⁻¹ := by group
    rw [e]; exact N.mul_mem hs2 (N.inv_mem h3)
  rw [ContinuousAt, tendsto_nhds]
  intro W hW hx
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hW.preimage (continuous_const.mul continuous_id : Continuous fun z => (ρ₁ σ₀).1.1 y₀ * z))
    (by simpa using hx)
  filter_upwards [key (H.toOpenSubgroup : Subgroup F) H.isNormal' H.toOpenSubgroup.isOpen'] with s hs
  have := hH hs
  simpa using this

theorem normalisedAutomorphisms_holds : Bel_Cut l := by
  intro F _ _ _ _ _ _ r b hF
  obtain ⟨e0, he0, h01⟩ := AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.proPPadicPowers_holds l F (b 0) hF.1
  obtain ⟨e1, he1, h11⟩ := AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.proPPadicPowers_holds l F (b 1) hF.1
  obtain ⟨lam, hl, hlb⟩ := exists_isHom_basis_values hF (fun i => if i = 0 then 1 else 0)
  have hl0 : lam (b 0) = 1 := by rw [hlb]; simp
  have hl1 : lam (b 1) = 0 := by rw [hlb]; simp
  refine ⟨normalisedAuts e0 e1 lam he0 he1 hl, fun β u hβ hb => exists_normalised_representative hF e0 e1 he0 he1 h01 h11 hl hl0 β u hβ hb,
    fun q hq hq2 hi => B_uniq hF e0 e1 he0 he1 h01 h11 hl hl0 hl1 q hq hq2 hi, ?_⟩
  intro G _ _ _ χ ρ ρ₁ hχ hρ hρ₁
  exact continuous_action_of_basis hF ρ₁ (continuous_normalised_basis_action hF e0 e1 he0 he1 h01 h11 hl hl0 hl1 χ hχ ρ ρ₁ hρ hρ₁)

end
end AbsoluteGrothendieck.GenusZeroProLGluing
