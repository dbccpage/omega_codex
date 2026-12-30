import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorDerivativeVanishing.LevelIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.JetDetermination

namespace AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.MagnusFoxCusps
  MvPowerSeries Matrix Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem projector_and_derivative_eq_of_level_atEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hM : isSemilinearModuleData p H a U) (k : ℕ) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (hMk : isNullColMatrix Th) (hDk : isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th) (n : ℕ)
    (Th' : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (hMn : isNullColMatrix Th') (hDn : isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U n) Th') :
    senMatrixConstTerm p Th = senMatrixConstTerm p Th' ∧
      ∀ l, senMatrixLinearCoeff p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th l = senMatrixLinearCoeff p (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) Th' l := by
  rcases Nat.eq_zero_or_pos R with hR0 | hR
  · subst hR0
    exact ⟨funext fun i => i.elim0, fun l => funext fun i => i.elim0⟩
  obtain ⟨Θ, hΘ⟩ := exists_matrix_senDeriv_firstJetAction_atEveryPrime hp2 hR hM k Th hDk
  have hcol : ∀ (j : Fin R) (x : Fin (R * (h + 1))),
      firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (fun y => Th y (j, 0)) x =
        firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) (fun y => Th' y (j, 0)) x := by
    intro j x
    have hs : tendstoZeroCofinite p (Pi.single (j, (0 : Fin h →₀ ℕ)) (1 : ℂ_[p])) :=
      AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_fin {(j, 0)} (Set.finite_singleton _) fun y hy => by
        rw [Set.mem_singleton_iff] at hy
        rw [Pi.single_apply, if_neg hy]
    have h1 := firstJetMap_infiniteMatrixMulVec_atEveryPrime hp2 hR hM Θ hΘ k Th hMk hDk _ hs
    have h2 := firstJetMap_infiniteMatrixMulVec_atEveryPrime hp2 hR hM Θ hΘ n Th' hMn hDn _ hs
    rw [infiniteMatrixMulVec_single] at h1 h2
    rw [h1, h2, firstJetMap_single (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (sharpRootEpsilonSubOneAtEveryPrime p hp2 n)]
  refine ⟨?_, fun l => ?_⟩
  · funext i j
    have := hcol j (finProdFinEquiv (i, 0))
    simpa [firstJetMap_apply, jetBasisIndex, jetMultiIndex_zero, senMatrixConstTerm] using this
  · funext i j
    have := hcol j (finProdFinEquiv (i, l.succ))
    simpa [firstJetMap_apply, jetBasisIndex, jetMultiIndex_succ, senMatrixLinearCoeff, div_eq_mul_inv] using this

end

end AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing
