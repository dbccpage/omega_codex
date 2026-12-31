import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.PolynomialFiniteness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senOperator_apply_fixedPoint_eq_zero_of_eq_zero_atEveryPrime (hsenEquivariant : SenOperatorEquivarianceAtEveryPrime p) (hEXT : SenOperatorOnFunctionsExistsAtEveryPrime p) (hp : 2 ≤ p) {X : Type}
    (a : padicInertiaSubgroup p → X → X) (x1 : X) (hx : ∀ σ, a σ x1 = x1) (T : Module.End ℂ_[p] (X → ℂ_[p]))
    (hT : IsSen p a T) (f : X → ℂ_[p]) (hf : f ∈ Fn p a) (h1 : f x1 = 0) : T f x1 = 0 := by
  obtain ⟨T', hT'⟩ := hEXT hp Unit (fun _ y => y)
  have h := (hsenEquivariant hp X Unit a (fun _ y => y) T T' (fun _ => x1) ⊤ (by simp)
    (fun σ _ _ => (hx σ).symm) hT hT' f hf).2
  have e : f ∘ (fun _ : Unit => x1) = 0 := by funext u; exact h1
  rw [e, map_zero] at h
  exact (congrFun h ()).symm

theorem polyDifferenceFiniteDim_of_senOperatorExists_atEveryPrime (hNU : CompletedGroupRingCoordinatesAtEveryPrime p) (hsenEquivariant : SenOperatorEquivarianceAtEveryPrime p) (hEXT : SenOperatorOnFunctionsExistsAtEveryPrime p) : PolyDifferenceFiniteDimAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hC T hT V hVn hVo j
  have hp : 2 ≤ p := hC.1.1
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
    obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p _ H B hp hDat.1 hDat.2.1
    refine ⟨fun f hf => ?_, LinearMap.range (coordCombinationLinearMap p ν), inferInstance, ?_⟩
    · obtain ⟨d, rfl, -⟩ := hrep f hf
      have hF : co p d ν ∈ Fn p (ac p ρ) := ⟨_, inferInstance, inferInstance, H, ν, B, d, hDat, rfl⟩
      refine ⟨hF, ?_, senOperator_apply_fixedPoint_eq_zero_of_eq_zero_atEveryPrime p hsenEquivariant hEXT hp (ac p ρ) 1 hac T hT _ hF⟩
      rw [hT _ H ν B Θ hDat hΘ d]
      exact hPol _
    · ext f
      simp only [SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨fun ⟨d, hd⟩ => ?_, fun hf => ?_⟩
      · rw [← hd]; exact hPol d
      · obtain ⟨d, hd, -⟩ := hrep f hf
        exact ⟨d, hd.symm⟩

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
