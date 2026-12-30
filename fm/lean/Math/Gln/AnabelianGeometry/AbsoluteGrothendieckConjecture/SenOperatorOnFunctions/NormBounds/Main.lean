import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.DivisibilitySubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.PolynomialFiniteness
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nrm_co_bound {X I : Type} [Fintype I] (e : I → ℂ_[p]) (ν : X → I → ℤ_[p]) {M : ℝ}
    (hM : 0 ≤ M) (he : ∀ i, ‖e i‖ ≤ M) (y : X) : ‖co p e ν y‖ ≤ M := by
  unfold co
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
  intro i _
  rw [norm_mul]
  calc ‖e i‖ * ‖padicIntToComplexPadic p (ν y i)‖ ≤ M * 1 :=
        mul_le_mul (he i) (AbsoluteGrothendieck.SenOperatorTraceBound.Ba.norm_padicIntToComplexPadic_le_one p _) (norm_nonneg _) hM
    _ = M := mul_one M

theorem nrm_of (hNU : CompletedGroupRingCoordinates p) (hMAG : MagnusExpansion p) : FunctionNormBound p := by
  classical
  intro hBND H0 F _ _ _ _ _ _ ρ hC T hT V hVn hVo j
  have hp : p ≠ 2 := hC.1.1
  obtain ⟨hPV, RV, bV, μV, hbV, hμV⟩ := hC.2.2 V hVo
  have hNo : ∀ k, IsOpen (nrm_N p V k : Set F) := nrm_N_open p hMAG V hVo hPV hbV hμV
  have hpos : ∀ x : ℝ, 0 ≤ (p : ℝ) ^ x := fun x => Real.rpow_nonneg (Nat.cast_nonneg p) x
  rcases j with _ | j
  · refine ⟨0, fun k => ⟨nrm_N p V k, nrm_N_normal p V hVn k, hNo k, nrm_N_le p V k,
      fun v hv => hv.2, fun h hh C hC y => ?_⟩⟩
    rw [nrm_pol_zero p _ h hh, map_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (hpos _) ((norm_nonneg _).trans (hC 1))
  · obtain ⟨R0, b0, hb0⟩ := hC.1.2.2.2.1
    have hBH : IsFreeProPContinuousAction p H0 F ρ b0 := ⟨hp, hC.1.2.1, hC.1.2.2.1, hb0, hC.1.2.2.2.2.1⟩
    obtain ⟨c, hc⟩ := hBND H0 F ρ R0 b0 V j hBH hVn hVo
    refine ⟨c, fun k => ⟨nrm_N p V k, nrm_N_normal p V hVn k, hNo k, nrm_N_le p V k,
      fun v hv => hv.2, fun h hh C hCb y => ?_⟩⟩
    have : (nrm_N p V k).Normal := nrm_N_normal p V hVn k
    have : Finite (F ⧸ nrm_N p V k) := Subgroup.quotient_finite_of_isOpen _ (hNo k)
    haveI : Fintype (F ⧸ nrm_N p V k) := Fintype.ofFinite _
    obtain ⟨-, R, b, μ, hb, hμ⟩ := hC.2.2 (nrm_N p V k) (hNo k)
    obtain ⟨ν, H, B, hν, hH, hDat, -, hrep⟩ := hNU H0 F ρ hC (nrm_N p V k) (hNo k) R b μ hb hμ j
    obtain ⟨d, rfl, hd⟩ := hrep h hh
    obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p _ H B hp hDat.1 hDat.2.1
    have hνρ : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (ρ σ y) i = ∑ i', B σ i i' * ν y i' := by
      intro σ hσ y i
      have e := hDat.2.2 σ hσ y i
      rwa [ac, dif_pos σ.2] at e
    have hΘb := hc k (nrm_N p V k) (fun v => Iff.rfl) R b μ ν hb hμ hν H B Θ hDat.1 hH hνρ
      hDat.2.1 hΘ
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCb 1)
    rw [hT _ H ν B Θ hDat hΘ d]
    apply nrm_co_bound p _ ν (mul_nonneg (hpos _) hC0)
    intro i'
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (hpos _) hC0)
    intro i _
    rw [norm_mul, mul_comm ‖d i‖]
    exact mul_le_mul (hΘb i i') (hd C hCb i) (norm_nonneg _) (hpos _)

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
