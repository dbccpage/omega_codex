import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.NormHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

section Over

attribute [local instance] isometricAutKrullTopology isTopologicalGroup_isometricAutFixing

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) {d e m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  (ι : Fin (d + 1) ↪ Fin g) (hg : d + 1 ≤ g) (hHT : openActionHodgeTateData p d e act c up)
  (Q : AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.finiteExtOpenFixer act m)
  (res : isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open) →* (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open).U)
  (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open) res) (t N : ℕ) (hm : 0 < m)
  (hHc : IsClosed (gaussFixedSubfield G Q.K Q.fix_open : Set G.CC))
  (hD : closure {s : G.CC | isAlgebraicOverSubfield (gaussFixedSubfield G Q.K Q.fix_open) s} = Set.univ)

def gaussBaseOver : openImageBaseOver d e act c up (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD) where
  io := G.io
  io_norm := G.io_norm
  memIffMemRangeEmbedding := fun y => G.memIffMemRangeEmbedding y
  res := restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res
  res_cont := continuous_restrictionToInertia G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open res hR
  res_open := by rw [range_restrictionToInertia G _ Q.fix_open res hR]; exact Q.fix_open
  io_equiv := fun σ x => smul_io_eq_io_restrict_smul G Q res hR σ x
  chi_eq := fun _ => rfl
  ι_eq := fun _ => rfl
  hd := rfl
  he := rfl
  hh := rfl
  act_eq := fun σ a =>
    congrArg (fun f : padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e) => f a)
      (hom_restrictionToActingGroup G Q res σ)
  c_eq := fun _ _ => rfl
  up_eq := fun _ _ => rfl
  smul_parameter_eq := fun σ j =>
    σ.2.2 _ (Ph_le_fixedClosureField_of_isClosed G ι hg Q.K Q.fix_open hHc (gaussPoint_mem_Ph G ι hg Q.K j))
  De_of := fun σ hσ => fix_of_C G Q.K Q.fix_open σ hσ
  res_mem := fun σ => Q.fix_le (res σ).2

end Over

theorem leafBaseOverGaussField_of_restriction (p : ℕ) [Fact p.Prime] (hRes : GaussFieldAbelConverse.RestrictionStatement) : AbsoluteGrothendieck.L0.BaseStatement p := by
  intro _ d e act c up hHT g G ι
  have hg : d + 1 ≤ g := by simpa using Fintype.card_le_of_embedding ι
  have hB : coordinateNormBounds c up := exists_norm_bounds_of_jointly_injective c up hHT.2.2.1 hHT.2.2.2.1 hHT.2.2.2.2.1
  obtain ⟨W, hW⟩ := exists_finite_values_iSup_norm_mod_zpow c hHT.2.2.1 hHT.2.2.2.2.1
  have hm : 0 < W.card + 1 := Nat.succ_pos _
  obtain ⟨Q⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.fld_exists act (W.card + 1)
  obtain ⟨t, -, ht⟩ := exists_pow_mul_ne_expConvergenceRadius (p := p) W (rootOfPPadicComplex_norm_pos (p := p) hm)
    (rootOfPPadicComplex_norm_lt (p := p) hm) (Nat.lt_succ_self _) (rootOfPPadicComplex_norm_pow (p := p) hm)
  have hav : ∀ a : padicRationalSpace p (d + 1 + e),
      ‖rootOfPPadicComplex p (W.card + 1)‖ ^ t * (⨆ j, ‖c j a‖) ≠ expConvergenceRadius p := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h0 : (⨆ j, ‖c j (0 : padicRationalSpace p (d + 1 + e))‖) = 0 := by simp
      rw [h0, mul_zero]
      exact (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne
    · obtain ⟨w, hw, k, hk⟩ := hW a ha
      rw [hk]
      exact ht w hw k
  obtain ⟨⟨res, hR⟩, -, hHc, hD, -⟩ :=
    hRes p G.CC (gaussFieldSettingZero G) (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open)
  obtain ⟨N, hN⟩ := exists_gaussFieldLeafBase_dominated G ι hg hHT Q res hR t hm hHc hD hB
  refine ⟨isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open), inferInstance, isometricAutKrullTopology _, isTopologicalGroup_isometricAutFixing _, isometricAutFixingMulSemiringAction _,
    gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD, gaussBaseOver G ι hg hHT Q res hR t N hm hHc hD, rfl,
    gaussFieldLeafBase_norm_hypotheses G ι hg hHT Q res hR t N hm hHc hD hB hN hav, hN, fun i => y_cast G ι hg i, rfl,
    fun j => rfl, fun γ k => γ.2.2 _ (gaussVariable_mem_gaussArithmeticForm G _ Q.fix_open k), fun σ u hu hσ => ?_⟩
  obtain ⟨γ0, rfl⟩ := hu
  exact exists_isometricAut_lift G _ Q.fix_open res hR σ _ (res γ0).2 hσ

end

end AbsoluteGrothendieck.W71.GaussFieldBase
