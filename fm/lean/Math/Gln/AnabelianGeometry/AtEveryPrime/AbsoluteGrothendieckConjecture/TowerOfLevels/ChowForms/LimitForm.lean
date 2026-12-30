import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.LimitForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.NoBasePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.HyperplaneSupport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.Convergence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.SupportPointsAlgebraic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.LimitFormExistence

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_limitChowForm_support_limitPoints_atEveryPrime (hI : InAtEveryPrime p) (hDec : WeightZeroOneDecompositionAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p)
    (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l : ℕ) :
    ∃ (δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)), SplitsOnHyperplanes p (Φ.C 0) δ Ch ∧ HasAlgebraicCoefficients p Ch ∧
      (∀ y, y ∈ Φ.LimitsOfVisiblePoints a l ↔ y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0) ∧
      (∀ y : Φ.J l → ℂ_[p], y ≠ 0 → Supp p Ch y → ∃ j, y (Φ.ι0 l j) ≠ 0) ∧
      (∀ y ∈ Φ.LimitsOfVisiblePoints a l, ∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j)) ∧ polynomialInSecondVariables p Ch (baseLevelHyperplane₃AtEveryPrime Φ l) ≠ 0 ∧
      ∀ x : Φ.I l, Φ.IsEventuallyVisiblePoint l x a → Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a a ≠ 0 → ∃ y ∈ Φ.LimitsOfVisiblePoints a l, Φ.PointTendsToClass l x y := by
  obtain ⟨δ, Ch, Cht, h⟩ := exists_isLimitChowForm₃_atEveryPrime hI hDec hNL hG Φ l
  have hF := chF_of_isLimitChowForm_atEveryPrime hI Φ l δ Ch Cht h
  have hB := Vt.exists_baseCoord_ne_zero_of_supp_atEveryPrime Φ hI hB0 l δ Ch Cht (vis_dim_one_and_vis_of_spec_hyperplane_atEveryPrime hI hG Φ l) h.1 h.2.2.1
    (h.2.2.2.mono fun t ht => ⟨(ht ℂ_[p]).1, fun y hy hS => ((ht ℂ_[p]).2 y hy).1 hS⟩)
  have hnz := chAt_baseLevelHyperplane_ne_zero₃_atEveryPrime hI Φ l δ Ch hF hB
  have hD : ∀ y, y ∈ Φ.LimitsOfVisiblePoints a l ↔
      y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 := fun y => by
    refine ⟨?_, fun ⟨a1, a2, a3⟩ => mem_limitPoints_of_supp_of_hyperplane₃_atEveryPrime hG hI hNL hB0 Φ a l δ Ch Cht h hnz y a1 a2 a3⟩
    rintro ⟨h1, x, hv, hat⟩
    obtain ⟨hg, -, hu, -⟩ := ((hB0 X A Φ).1 l x).2.2.1 a y hat h1
    obtain ⟨y', b1, b2, b3, b4⟩ := exists_limit_point_at_supp_hyperplane_atEveryPrime hI hNL hB0 Φ a l δ Ch Cht h hnz x hv hg
    rw [← hu y' b2 b1]
    exact ⟨b1, b3, b4⟩
  refine ⟨δ, Ch, hF, h.2.1, hD, hB, fun y hy => ?_, hnz, fun x hv hg => ?_⟩
  · obtain ⟨h1, hS, hH⟩ := (hD y).1 hy
    exact isAlgebraic_of_supp_baseLevelHyperplane_atEveryPrime hI Φ l δ Ch hF hnz y hS hH _ h1
  · obtain ⟨y, b1, b2, -⟩ := exists_limit_point_at_supp_hyperplane_atEveryPrime hI hNL hB0 Φ a l δ Ch Cht h hnz x hv hg
    exact ⟨y, ⟨b1, x, hv, b2⟩, b2⟩

end

end AbsoluteGrothendieck.LevelTower.Yy
