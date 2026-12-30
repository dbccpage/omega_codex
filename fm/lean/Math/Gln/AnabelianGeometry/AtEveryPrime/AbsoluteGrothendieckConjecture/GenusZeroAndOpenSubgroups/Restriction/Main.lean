import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem restrictionToOpenSubgroup_holds₃_atEveryPrime : RestrictionStatementAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp V g' n' α' β' y hV hM' hC
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  have hNn : V.normalCore.Normal := Subgroup.normalCore_normal V
  have hNV : V.normalCore ≤ V := V.normalCore_le
  choose e he he1 _ using hyp.2.2
  obtain ⟨H1, hH1o, h10, hL⟩ := vanishingOfLocalVanishing_holds₂_atEveryPrime p H0 F ρ g n α β x hyp e he he1 V.normalCore hNn hNo
  have hK : actionPreservesSubgroup p ρ H1 V := by
    intro σ hσ u
    have hm := hNV ((hL σ hσ).1 u)
    exact ⟨fun h => V.inv_mem_iff.1 ((V.mul_mem_cancel_right h).1 hm),
      fun h => (V.mul_mem_cancel_left (V.inv_mem h)).1 hm⟩
  have hρ1 : ∀ (σ : H1) (v : V), ((restrictedActionHom p V ρ H1 h10 hK σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v :=
    fun _ _ => rfl
  have hfree : IsFreeProP p (⊤ : Subgroup V) := by
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := hM'.1; omega⟩
    exact EquivariantQuotient.quo_free α' β' y hM'
  refine ⟨H1, h10, restrictedActionHom p V ρ H1 h10 hK, hρ1, ⟨⟨hyp.1.1, hH1o, proP_subgroup_of_isOpen p hyp.1.2.2.1 hV, hfree,
    isAction_restrict_subgroup p _ hρ1 hyp.1.2.2.2.2.1, restriction_g1 p _ hρ1 hV hH1o hyp.1.2.2.2.2.2⟩, hM', fun j => ?_⟩,
    fun hZ d hd => ?_, weightsZeroOne_restrict_open p _ hρ1 hV⟩
  · obtain ⟨c, t, hct⟩ := hC.1 j
    have hy1 : (y j : F) ∈ Cyc (t * e c (Multiplicative.ofAdd 1) * t⁻¹) := by
      rw [he1]
      exact (hct ▸ CuspGroups₂.grp_self (y j : F) : (y j : F) ∈ Cyc (t * x c * t⁻¹) ⊓ V).1
    obtain ⟨a, ha⟩ := CuspWeights.cyc_range p (e c) (he c) t _ hy1
    let f : Multiplicative ℤ_[p] →* F :=
      ((MulAut.conj t).toMonoidHom.comp (e c)).comp (CuspGroups₂.padicMulHom p a)
    have hfc : Continuous f :=
      ((continuous_const.mul ((he c).comp (CuspGroups₂.padicMulHom_cont p a))).mul continuous_const)
    have hfv : ∀ b : ℤ_[p], f (Multiplicative.ofAdd b) = t * e c (Multiplicative.ofAdd (a * b)) * t⁻¹ := by
      intro b
      show t * e c (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd b)) * t⁻¹ = _
      rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd]
    have hf1 : f (Multiplicative.ofAdd 1) = (y j : F) := by rw [hfv, mul_one, ha]
    have hfV : ∀ b, f b ∈ V := by
      intro b
      have h1 := CuspGroups₂.padicInt_hom_mem_cyc p f hfc b
      rw [hf1, hct] at h1
      exact h1.2
    refine ⟨f.codRestrict V hfV, Continuous.subtype_mk hfc _, Subtype.ext hf1, fun σ => ?_⟩
    obtain ⟨hz, hs⟩ := hL ⟨σ, h10 σ.2⟩ σ.2
    obtain ⟨s, hsN, hs⟩ := hs c
    have hw : ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹ ∈ V := by
      have h1 : ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹ = t * (t⁻¹ * ρ ⟨σ, h10 σ.2⟩ t * s) * t⁻¹ := by group
      rw [h1]
      exact hNV (hNn.conj_mem _ (V.normalCore.mul_mem (hz t) hsN) t)
    refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
    show ρ ⟨σ, h10 σ.2⟩ (y j : F) = (ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹) *
      f (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹)⁻¹
    rw [hfv, ha, map_mul, map_mul, map_inv, hs, mul_comm a]
    group
  · obtain ⟨c, t, hdc⟩ := hZ (coe_mem_ZG_of_mem_ZG_restrict p _ hρ1 hyp.1.2.2.2.2.2 d hd)
    obtain ⟨j, v, hv, hjv⟩ := hC.2 c t
    have h1 : (d : F) ∈ Cyc (v * (y j : F) * v⁻¹) := hjv ▸ ⟨hdc, d.2⟩
    exact ⟨j, ⟨v, hv⟩, mem_cyc_of_coe_mem_cyc _ d h1⟩

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
