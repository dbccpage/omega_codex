import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModuleRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.AnalyticHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorsTateAlgebra
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorDerivativeVanishing.LevelIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.EigenvectorValues

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
open AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations MvPowerSeries Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem foxModule_rank_le_two (hAN : MatrixFamilyRankLeTwo p) (hFIB : foxFibresAtTorsionPoints p) {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (hp2 : 2 ≤ p)
    {h : ℕ} {b : Fin h → (⊤ : Subgroup c.F)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)} {rh : Fin h → padicIntMvPowerSeries p h} {s : Fin h → ℂ_[p]}
    {π : Equiv.Perm (Fin h)} (hc : OneAtEveryPrime c) (hT : TwistedClassWeightsAtEveryPrime c) (hF : foxData p c b a U rh s π)
    (T0 : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]) (hM0 : isNullColMatrix T0)
    (hD0 : isSenDerivMatrix p B.H0 (rescaledActionMatrixAtEveryPrime p hp2 a U 0) T0) (hPP : senMatrixConstTerm p T0 * senMatrixConstTerm p T0 = senMatrixConstTerm p T0) :
    ∃ φ : Fin h → ℂ_[p], ∀ y : Fin h → ℂ_[p], y ᵥ* senMatrixConstTerm p T0 = 0 →
      senMatrixConstTerm p T0 *ᵥ (fun i => s i * y (π i)) = (fun i => s i * y (π i)) ∧
      (senMatrixConstTerm p T0 * (firstOrderMatrixCombination p (sharpRootEpsilonSubOneAtEveryPrime p hp2 0) T0 y + vecMulVec (fun i => s i * y (π i)) φ -
        (φ ⬝ᵥ fun i => s i * y (π i)) • (1 : Matrix (Fin h) (Fin h) ℂ_[p])) * senMatrixConstTerm p T0).rank ≤ 2 := by
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  obtain ⟨-, C0, hC0⟩ := existsBoundedActionDerivative_holds_atEveryPrime p hp3 B.H0 a U hF.mod
  choose Th hThM hThN hThD using hC0
  have hpin := fun k => AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing.projector_and_derivative_eq_of_level_atEveryPrime p hp2 hF.mod k (Th k) (hThM k) (hThD k) 0 T0 hM0 hD0
  set f : Fin h → MvPowerSeries (Fin h) ℂ_[p] := fun i => seriesToPadicComplex p (rh i) with hf
  have hval : ∀ k z, isLevelTorsionPoint p k z → ∀ i, evalCpPowerSeries p z (f i) = s i * z (π i) := fun k z hz i =>
    hF.val z (AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.norm_lt_one_of_isTorsionPointOfLevel hz) i
  have hT0 : ∀ k, isLevelTorsionPoint p k (0 : Fin h → ℂ_[p]) := fun _ _ => by simp
  have h0 : ∀ i, coeff 0 (f i) = 0 := fun i => by
    rw [← ev0_eq, hval 0 0 (hT0 0)]
    simp
  have hAE := fun k => rk_AE p hp2 hF.mod hF.cst k (Th k) (hThM k) (hThD k) rh hF.eig
  have hrel : ∀ k z, isLevelTorsionPoint p k z →
      seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (Th k)) *ᵥ seriesVectorEval p z f = 0 ∧ ∀ y : Fin h → ℂ_[p],
      y ᵥ* senMatrixConstTerm p T0 = 0 →
      seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (Th k)) *ᵥ seriesVectorEval p z (directionalDerivationVector p y f) +
        seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (Th k))) *ᵥ seriesVectorEval p z f = 0 := by
    intro k z hz
    refine ⟨(torsion_point_relations_of_eigenvector_atEveryPrime p hp2 k (Th k) (hThM k) _ 0 (fun j => by simp) f (fun j => co_toC_mem p k _)
      (hAE k) z hz).1, fun y hy => (torsion_point_relations_of_eigenvector_atEveryPrime p hp2 k (Th k) (hThM k) _ y (fun j => ?_) f
      (fun j => co_toC_mem p k _) (hAE k) z hz).2⟩
    rw [(hpin k).1]
    exact congrFun hy j
  have hev0 : ∀ k, seriesMatrixEval p 0 (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (Th k)) = 1 - senMatrixConstTerm p T0 := fun k => by
    rw [(oneSubSenMatrixAtZero_holds p h h _ (Th k) 0).1, (hpin k).1]
  have hg2 : 2 ≤ c.g := c.hyp.1.2.2.2.2.2
  have hcard := hF.card
  have hC1 : (1 : ℝ) ≤ max 1 ((p : ℝ) ^ C0) := le_max_left _ _
  obtain ⟨φ, hφ⟩ := hAN c.g h (fun k => oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (Th k)) f (senMatrixConstTerm p T0)
    (firstOrderMatrixCombination p (sharpRootEpsilonSubOneAtEveryPrime p hp2 0) T0) s (fun _ _ _ => 0) π (max 1 ((p : ℝ) ^ C0)) (by omega) (by linarith) hF.sne
    (fun k i j => by
      obtain ⟨e1, e2⟩ := gaussNorm_oneSubSenMatrix_entry_le_atEveryPrime p hp2 k (Th k) (hThM k) i j
      refine ⟨e1, e2.trans (max_le ?_ ((hThN k).trans ?_))⟩
      · exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hp1)
      · rw [Real.rpow_add (by linarith), Real.rpow_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (fun k i => ⟨co_toC_mem p k _, le_trans
      (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.bounded_mem (fun _ => ⟨torsionRadius_pos (p := p) k, torsionRadius_lt_one (p := p) k⟩)
        (h := seriesToPadicComplex p (rh i)) (fun t => norm_rankOneBaseCp_iota_le_one (p := p) (coeff t (rh i)))).2 hC1⟩)
    (fun k z hz i => by
      rw [hval k z hz i]
      simp [contractionCoeffAtRoots])
    (fun k z hz => (hFIB B c hp2 h b a U rh s π hc hT hF k (Th k) (hThM k) (hThD k) z hz).1 (Th (k + 1))
      (hThM _) (hThD _))
    hPP
    (rk_rank p hF.card _ T0 hPP f s π hF.sne h0 hF.lin (rk_AE p hp2 hF.mod hF.cst 0 T0 hM0 hD0 rh hF.eig))
    hev0
    (fun k y => by
      rw [(oneSubSenMatrixAtZero_holds p h h _ (Th k) y).2]
      simp only [firstOrderMatrixCombination, (hpin k).2])
    (fun k z hz hz0 => (hFIB B c hp2 h b a U rh s π hc hT hF k (Th k) (hThM k) (hThD k) z hz).2 hz0 (hrel k z hz).1)
    hrel
  refine ⟨φ, fun y hy => ⟨?_, ?_⟩⟩
  · have h1 := (hrel 0 0 (hT0 0)).2 y hy
    have h2 : seriesVectorEval p 0 f = 0 := funext fun i => by rw [seriesVectorEval, ev0_eq, h0]; rfl
    rw [h2, mulVec_zero, add_zero, hev0, rk_xy p f s π hF.lin, sub_mulVec, one_mulVec, sub_eq_zero] at h1
    exact h1.symm
  · have h1 := hφ y hy
    rwa [rk_xy p f s π hF.lin] at h1

end

end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
