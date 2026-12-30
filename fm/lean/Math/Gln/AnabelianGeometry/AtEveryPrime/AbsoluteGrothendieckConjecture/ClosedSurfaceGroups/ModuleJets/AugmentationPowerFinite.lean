import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.AugmentationPowerFinite
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Naturality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.PolynomialFiniteness

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds

noncomputable section
variable (p : ℕ) [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem pol_subset_finiteDimensional_atEveryPrime (hp : 2 ≤ p) (hAct : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F) (hVn : V.Normal)
    (hVo : IsOpen (V : Set F)) (hPV : ProP p V) {H : Subgroup (padicInertiaSubgroup p)} (hHo : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hHH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V) {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}
    (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T)
    (j : ℕ) : (∀ f ∈ Pol p V (j + 1), f ∈ Fn p (ac p ρ) ∧ Continuous (T f) ∧ (f 1 = 0 → T f 1 = 0)) ∧
      ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ Pol p V (j + 1) ⊆ S := by
  classical
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  haveI : Fintype (F ⧸ V) := Fintype.ofFinite _
  have hac : ∀ σ, ac p ρ σ 1 = 1 := fun σ => by unfold ac; split_ifs <;> simp
  obtain ⟨B, hDat⟩ := exists_dat_cosetMagnusCoordinate p ρ hAct V hVo hPV hHo hHH0 hK hb hμ j
  have hrep := cosetMagnusCoordinate_exp p V μ j (magnusExpansion_holds₂ p) hVo hPV hb hμ
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p _ H B hp hDat.1 hDat.2.1
  refine ⟨fun f hf => ?_, LinearMap.range (coordCombinationLinearMap p (cosetMagnusCoordinate p V μ j)), inferInstance, fun f hf => ?_⟩
  · obtain ⟨d, rfl, -⟩ := hrep f hf
    have hF : co p d (cosetMagnusCoordinate p V μ j) ∈ Fn p (ac p ρ) := ⟨_, inferInstance, inferInstance, H, _, B, d, hDat, rfl⟩
    refine ⟨hF, ?_, senOperator_apply_fixedPoint_eq_zero_of_eq_zero_atEveryPrime p (FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p) (SenOperatorExistence.ext_main_atEveryPrime p) hp (ac p ρ) 1 hac T hT _ hF⟩
    rw [hT _ H _ B Θ hDat hΘ d]
    exact (cosetMagnusCoordinate_co_pol p V μ j hVo hμ _).1
  · obtain ⟨d, hd, -⟩ := hrep f hf
    exact ⟨d, hd.symm⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
