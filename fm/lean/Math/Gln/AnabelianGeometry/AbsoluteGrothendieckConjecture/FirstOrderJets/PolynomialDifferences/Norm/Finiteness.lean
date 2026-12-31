import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.PolynomialFiniteness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem polyDifferenceFiniteDim_of_senOperator (hNU : CompletedGroupAlgebraCoordinates p) (hsenEquivariant : SenOperatorEquivariance p) (hEXT : AuxiliaryIntermediateStatement p) : PolyDifferenceFiniteDim p := by
  classical
  intro H0 F _ _ _ _ _ _ _ ρ hC T hT V hVn hVo j
  have hp : p ≠ 2 := hC.1.1
  haveI : V.Normal := hVn
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  haveI : Fintype (F ⧸ V) := Fintype.ofFinite _
  obtain ⟨-, R, b, μ, hb, hμ⟩ := hC.2.2 V hVo
  have hac : ∀ σ, ac p ρ σ 1 = 1 := fun σ => by unfold ac; split_ifs <;> simp
  rcases j with _ | j
  · obtain ⟨ν, H, B, -, -, hDat, -, -⟩ := hNU H0 F ρ hC V hVo R b μ hb hμ 0
    have h0 : (0 : F → ℂ_[p]) ∈ Fn p (ac p ρ) :=
      ⟨_, inferInstance, inferInstance, H, ν, B, 0, hDat, by funext y; simp [co]⟩
    have hP0 : (0 : F → ℂ_[p]) ∈ Pol p V 0 := ⟨continuous_const, fun l _ hl y => by
      rw [List.length_eq_zero_iff.1 hl]; simp [dif]⟩
    refine ⟨fun f hf => ?_, ⊥, inferInstance, ?_⟩
    · rw [nrm_pol_zero p V f hf, map_zero]
      exact ⟨h0, hP0, fun _ => rfl⟩
    · ext f
      simp only [Submodule.bot_coe, Set.mem_singleton_iff]
      exact ⟨fun h => by rw [h]; exact hP0, nrm_pol_zero p V f⟩
  · obtain ⟨ν, H, B, -, -, hDat, hPol, hrep⟩ := hNU H0 F ρ hC V hVo R b μ hb hμ j
    obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p _ H B hp hDat.1 hDat.2.1
    refine ⟨fun f hf => ?_, LinearMap.range (coordCombinationLinearMap p ν), inferInstance, ?_⟩
    · obtain ⟨d, rfl, -⟩ := hrep f hf
      have hF : co p d ν ∈ Fn p (ac p ρ) := ⟨_, inferInstance, inferInstance, H, ν, B, d, hDat, rfl⟩
      refine ⟨hF, ?_, nrm_T1 p hsenEquivariant hEXT hp (ac p ρ) 1 hac T hT _ hF⟩
      rw [hT _ H ν B Θ hDat hΘ d]
      exact hPol _
    · ext f
      simp only [SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨fun ⟨d, hd⟩ => ?_, fun hf => ?_⟩
      · rw [← hd]; exact hPol d
      · obtain ⟨d, hd, -⟩ := hrep f hf
        exact ⟨d, hd.symm⟩

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
