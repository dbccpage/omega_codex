import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.GaloisAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.CuspElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Kernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GmDatAtEveryPrime
open AbsoluteGrothendieck.CrossedProductTowers.GM.GmDat
variable (D : GmDatAtEveryPrime p)

abbrev gm_Y (hEx : GenusZeroDataExistAtEveryPrime p) : CtxAtEveryPrime p where
  H0 := D.cappedInertiaSubgroup₂
  F := D.gm_Q
  ρ := D.gm_ρY
  g := D.gU
  n := D.m
  α := fun j => D.cappedProjectionHom (D.αU j)
  β := fun j => D.cappedProjectionHom (D.βU j)
  x := fun a => D.cappedProjectionHom (D.y a.castSucc)
  hyp := D.cappedGroup_marked_hypotheses
  w01 := D.gm_hWY
  good := hEx.2.2.1 D.cappedInertiaSubgroup₂ D.gm_Q D.gm_ρY D.gU D.m _ _ _ D.cappedGroup_marked_hypotheses D.gm_hWY D.e1 D.atCusp_cappedProjectionHom

theorem gm_ρG_cont : Continuous fun q : D.G2 × D.U => D.gm_ρG q.1 q.2 :=
  restrictActionToStableSubgroup_cont D.U (D.A.ρ1.comp D.gm_inc) D.capped_action_mem_openSubgroup
    (D.A.cont.comp ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      continuous_snd))

theorem gm_ρQ_mk (σ : D.G2) (z : D.U) : D.gm_ρQ σ (z : D.gm_Q) = ((D.gm_ρG σ z : D.U) : D.gm_Q) :=
  quotientGroupAction_mk D.gm_K D.gm_ρG D.capped_action_mem_kernel σ z

theorem gm_ρG_y (e : Fin (D.m + 1)) (σ : D.G2) : ∃ w : D.U, D.gm_ρG σ (D.y e) =
    w * D.ye e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * w⁻¹ := by
  obtain ⟨w, hw, hwe⟩ := D.hkeep e (D.gm_inc σ) σ.2
  refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
  rw [gm_ρG_apply, hwe]
  rfl

abbrev cappedArithAction (hEx : GenusZeroDataExistAtEveryPrime p) (ht : HasHodgeTateHomology D.gm_ρQ) : ArithAtEveryPrime (D.gm_Y hEx) where
  G1 := D.G2
  G1_open := D.galoisSubgroup_isOpen
  ρ1 := D.gm_ρQ
  cont := quotientGroupAction_cont D.gm_K D.gm_ρG D.capped_action_mem_kernel D.gm_ρG_cont
  mem := fun _ => Iff.rfl
  res := by
    intro τ σ hστ
    ext q
    induction q using QuotientGroup.induction_on with | _ z => ?_
    show D.gm_ρQ σ (z : D.gm_Q) = D.gm_ρY τ (D.cappedProjectionHom z)
    rw [gm_ρQ_mk, ← D.cappedProjectionHom_action]
    show D.cappedProjectionHom (D.gm_ρG σ z) = D.cappedProjectionHom (D.restrictedInertiaAction₂ τ z)
    congr 1
    apply Subtype.ext
    rw [gm_ρG_apply]
    show _ = ((D.ρU (Subgroup.inclusion D.cappedInertiaSubgroup_le₂ τ) z : D.U) : D.X.F)
    rw [D.hρU, D.A.res ⟨τ, _⟩ (D.gm_inc σ) hστ]
    rfl
  marked := by
    intro c
    refine ⟨D.cappedProjectionHom.comp (D.ye c.castSucc), D.continuous_cappedProjectionHom.comp (D.continuous_family₂ _), ?_, fun σ => ?_⟩
    · show D.cappedProjectionHom (D.ye c.castSucc _) = _
      rw [D.cuspParam_one]
    · obtain ⟨w, hw⟩ := D.gm_ρG_y c.castSucc σ
      refine ⟨D.cappedProjectionHom w, ?_⟩
      show D.gm_ρQ σ (D.y c.castSucc : D.gm_Q) = _
      rw [gm_ρQ_mk, hw]
      rfl
  ht := ht

theorem gm_cap (hEx : GenusZeroDataExistAtEveryPrime p) (ht : HasHodgeTateHomology D.gm_ρQ) : AbsoluteGrothendieck.CrossedProductTowers.CapAtEveryPrime D.A (D.cappedArithAction hEx ht) D.U D.y0 D.cappedProjection := by
  refine ⟨D.hU, D.hy0, ?_, ?_, ?_, ?_, ?_, ?_, D.galoisSubgroup_le, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (D.U : Set D.X.F).domRestrict D.cappedProjection = fun u : D.U => (u : D.gm_Q) := by
      funext u
      exact D.cappedProjection_coe u
    rw [this]
    exact D.continuous_cappedProjectionHom
  · intro u hu u' hu'
    have h1 := D.cappedProjection_coe ⟨u * u', D.U.mul_mem hu hu'⟩
    have h2 := D.cappedProjection_coe ⟨u, hu⟩
    have h3 := D.cappedProjection_coe ⟨u', hu'⟩
    change D.cappedProjection (u * u') = D.cappedProjection u * D.cappedProjection u'
    rw [h1, h2, h3]
    rfl
  · intro γ
    induction γ using QuotientGroup.induction_on with | _ z => ?_
    exact ⟨z, z.2, D.cappedProjection_coe z⟩
  · exact D.gm_ker
  · exact D.gm_cusp
  · exact fun τ hτ => D.hH1 (D.cappedInertiaSubgroup_le₂ hτ)
  · intro σ σ' hσ u hu
    have hσ' : σ = D.gm_inc σ' := Subtype.ext hσ
    subst hσ'
    refine ⟨D.capped_action_mem_openSubgroup σ' u hu, ?_⟩
    have h2 := D.cappedProjection_coe ⟨u, hu⟩
    have h1 := D.cappedProjection_coe (D.gm_ρG σ' ⟨u, hu⟩)
    change D.cappedProjection ((D.gm_ρG σ' ⟨u, hu⟩ : D.U) : D.X.F) = D.gm_ρQ σ' (D.cappedProjection u)
    rw [h1, h2]
    exact (D.gm_ρQ_mk σ' _).symm

end GmDatAtEveryPrime

end

end AbsoluteGrothendieck.CrossedProductTowers.GM
