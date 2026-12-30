import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenOperatorModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.OperatorFromTilt
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.PadicComplex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Example
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.TiltFaithfulness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

theorem existsSenOperatorOfTilt_of_tateSen (hT23 : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p)
    (hD0 : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p → AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p →
      AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p)
    (hDB : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → AbsoluteGrothendieck.SenDataFromTilt.Claim.existsDifferentiableBasis p) : ExistsSenOperatorOfTilt := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H0 U hG
  exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.exists_senOperator_of_tilt_bound p hp3 Cb TD
    (AbsoluteGrothendieck.SenDataFromTilt.Claim.Claim_of_parts hp3 TD AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis (hT23 p hp3)
      (hD0 p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 TD) (hT23 p hp3)) (hDB p hp3)) R H0 U hG

theorem jetConditionOfTilt_of_diffQuotientLimitZero (hT23 : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p)
    (hD0 : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p → AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p →
      AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) : JetConditionOfTilt :=
  AbsoluteGrothendieck.SenDataFromTilt.J.jet_condition_of_diff_quotient_zero fun p _ hp3 _Cb _ _ _ _ _ _ TD =>
    hD0 p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 TD) (hT23 p hp3)

theorem tiltExists_of (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hS : AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.existsSolvableQuotient p) : tiltDataExists p :=
  ⟨AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.tiltDataOfChain (AbsoluteGrothendieck.SenDataFromTilt.T1.padicComplexPreTiltData p) hp2
      (AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.chainC_of_solv hS) (AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.hasSharpApproxModP_cyclotomicCharKer _)⟩⟩

def padicComplexTiltData (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : CyclotomicTiltData p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) :=
  AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.tiltDataOfApprox (AbsoluteGrothendieck.SenDataFromTilt.T1.padicComplexPreTiltData p) hp2 (AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.hasSharpApproxModP_cyclotomicCharKer _)

theorem tiltDataExists_of_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : tiltDataExists p :=
  ⟨AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨padicComplexTiltData p hp2⟩⟩

theorem tateSenTraceCp_of_three_le (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) : tateSenTraceCp p :=
  AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 (padicComplexTiltData p (by omega))

theorem kummerGaloisDataExample_holds : KummerGaloisDataExample :=
  AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.inst_T1C fun p _ hp3 => tateSenTraceCp_of_three_le p hp3

theorem O1_ofD0 (hD0 : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p →
      AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p → AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) : ExistsSenOperatorOfTilt := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H0 U hG
  exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.exists_senOperator_of_tilt_bound p hp3 Cb TD
    (AbsoluteGrothendieck.SenDataFromTilt.Claim.tiltCongruentCocyclesDerivatives_of_pieces AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)
      (hD0 p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 TD) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)) hp3 TD) R H0 U hG

theorem J_ofD0 (hD0 : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p →
      AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p → AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) : JetConditionOfTilt :=
  jetConditionOfTilt_of_diffQuotientLimitZero (fun _ _ hp3 => AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3) hD0

theorem Sen_ofD0 (hD0 : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p →
      AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p → AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) : ExistsSenModuleOfTilt :=
  AbsoluteGrothendieck.SenDataFromTilt.SenOperatorModule.existsSenModuleOfTilt_of_operator_of_jet (O1_ofD0 hD0) (J_ofD0 hD0)

theorem derivative_eq_zero_of_fixed_by_open_subgroup : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p →
    AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjection p → AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
  fun _ _ hp3 hT1C hT23 => AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 hT1C hT23

theorem existsSenOperatorOfTilt_holds : ExistsSenOperatorOfTilt := O1_ofD0 derivative_eq_zero_of_fixed_by_open_subgroup

theorem jetConditionOfTilt_holds : JetConditionOfTilt := J_ofD0 derivative_eq_zero_of_fixed_by_open_subgroup

theorem existsSenModuleOfTilt_holds : ExistsSenModuleOfTilt := Sen_ofD0 derivative_eq_zero_of_fixed_by_open_subgroup

theorem senDataModuleLeaf_holds : senDataModuleLeaf := AbsoluteGrothendieck.SenDataFromTilt.SenOperatorModule.free_module_form_of_sen_operator existsSenModuleOfTilt_holds

theorem exists_leafBundle_realizes_senData_decomposes (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (hG : isSenGaloisData p R H0 U) :
    ∃ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), IsSenDataOfCocycle p hp3 H0 U D ∧
      ∃ C C' : Matrix (Fin D.R) (Fin D.R) (rankOneBaseCp p).PS,
      ∃ N : leafBundle (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3),
        leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N :=
  senDataModuleLeaf_holds p hp3 (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) (padicComplexTiltData p (by omega)) R H0 U hG

theorem kummer_exists_leafBundle_realizes_decomposes (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ (π ζ : ℕ → ℂ_[p]) (c : padicInertiaSubgroup p → ℤ_[p]), IsKummerCocycleOfPrime p π ζ c ∧
      (∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ kummerCocycleMatrix p c σ ≠ 1) ∧
      ∃ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), IsSenDataOfCocycle p hp3 ⊤ (kummerCocycleMatrix p c) D ∧
        ∃ C C' : Matrix (Fin D.R) (Fin D.R) (rankOneBaseCp p).PS,
        ∃ N : leafBundle (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3),
          leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N := by
  obtain ⟨π, ζ, c, hk, hG, hnf⟩ := kummerGaloisDataExample_holds p hp3
  exact ⟨π, ζ, c, hk, hnf, exists_leafBundle_realizes_senData_decomposes p hp3 2 ⊤ (kummerCocycleMatrix p c) hG⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.Top
