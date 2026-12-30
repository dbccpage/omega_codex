import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.SupportAlgebraic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Convergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.SupportLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisiblePoints.NoBasePoints

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_limitForm_supp_and_visible_limits (hI : In p) (hDec : WeightZeroOneDecomposition p) (hNL : LevelMatricesCocycle p) (hB0 : AncestorLimitsBaseLevel p)
    (X : Ctx p) (A : Arith X) (hG : G0 X) (Φ : Fam A) (a : Φ.J 0) (l : ℕ) :
    ∃ (δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)), SplitsOnHyperplanes p (Φ.C 0) δ Ch ∧ HasAlgebraicCoefficients p Ch ∧
      (∀ y, y ∈ Φ.VisibleLimitPoints₄ a l ↔ y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0) ∧
      (∀ y : Φ.J l → ℂ_[p], y ≠ 0 → Supp p Ch y → ∃ j, y (Φ.ι0 l j) ≠ 0) ∧
      (∀ y ∈ Φ.VisibleLimitPoints₄ a l, ∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j)) ∧ polynomialInSecondVariables p Ch (levelZeroHyperplane₂ Φ l) ≠ 0 ∧
      ∀ x : Φ.I l, Φ.IsEventuallyVisible₄ l x a → Φ.EtaCoordsLevelZero (Φ.ancestorZero l x) a a ≠ 0 → ∃ y ∈ Φ.VisibleLimitPoints₄ a l, Φ.PointTendsTo₆ l x y := by
  obtain ⟨δ, Ch, Cht, h⟩ := exists_isLimitChowForm₂ hI hDec hNL hG Φ l
  have hF := splitsOnHyperplanes_of_isLimitChowForm hI Φ l δ Ch Cht h
  have hB := VisiblePointTransport.exists_iota0_ne_zero_of_supp₂ Φ hI hB0 l δ Ch Cht (visible_dim_one_and_visible_of_spec hI hG Φ l) h.1 h.2.2.1
    (h.2.2.2.mono fun t ht => ⟨(ht ℂ_[p]).1, fun y hy hS => ((ht ℂ_[p]).2 y hy).1 hS⟩)
  have hnz := chAt_levelZeroHyperplane_ne_zero₂ hI Φ l δ Ch hF hB
  have hD : ∀ y, y ∈ Φ.VisibleLimitPoints₄ a l ↔
      y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 := fun y => by
    refine ⟨?_, fun ⟨a1, a2, a3⟩ => mem_limitPoints_of_supp_of_hyperplane₂ hG hI hNL hB0 Φ a l δ Ch Cht h hnz y a1 a2 a3⟩
    rintro ⟨h1, x, hv, hat⟩
    obtain ⟨hg, -, hu, -⟩ := ((hB0 X A Φ).1 l x).2.2.1 a y hat h1
    obtain ⟨y', b1, b2, b3, b4⟩ := exists_limit_point_of_visible_class hI hNL hB0 Φ a l δ Ch Cht h hnz x hv hg
    rw [← hu y' b2 b1]
    exact ⟨b1, b3, b4⟩
  refine ⟨δ, Ch, hF, h.2.1, hD, hB, fun y hy => ?_, hnz, fun x hv hg => ?_⟩
  · obtain ⟨h1, hS, hH⟩ := (hD y).1 hy
    exact isAlgebraicOverSubfield_of_supp_levelZeroHyperplane hI Φ l δ Ch hF hnz y hS hH _ h1
  · obtain ⟨y, b1, b2, -⟩ := exists_limit_point_of_visible_class hI hNL hB0 Φ a l δ Ch Cht h hnz x hv hg
    exact ⟨y, ⟨b1, x, hv, b2⟩, b2⟩

theorem eq_zero_of_sum_theta_mul_eq_zero₃ {g : ℕ} (G : GaussField₂ p g) (c : Fin g → ℂ_[p]) (h : ∑ j, G.θ j * G.io (c j) = 0) : c = 0 := by
  have hl := (algebraicIndependent_theta₂ G).linearIndependent
  have h2 : ∑ j, c j • G.θ j = 0 := by
    rw [← h]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]; rfl
  funext j
  exact Fintype.linearIndependent_iff.mp hl c h2 j

end
end AbsoluteGrothendieck.W77.LimitChowForm
