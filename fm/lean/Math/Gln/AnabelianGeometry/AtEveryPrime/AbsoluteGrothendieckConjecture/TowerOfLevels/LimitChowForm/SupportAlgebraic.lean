import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.SupportAlgebraic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Exponents

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem isAlgebraicOverSubfield_of_supp_levelZeroHyperplane_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (hF : SplitsOnHyperplanes p (Φ.C 0) δ Ch)
    (hnz : polynomialInSecondVariables p Ch (levelZeroHyperplane₂AtEveryPrime Φ l) ≠ 0) (y : Φ.J l → Φ.C 0) (hS : Supp p Ch y)
    (hH : ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0) (j0 : Φ.J l) (h1 : y j0 = 1) :
    ∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j) := by
  classical
  have hth : ∀ i, levelZeroHyperplane₂AtEveryPrime Φ l i ∈ (Φ.z 0).G.FF := fun i =>
    Subfield.sum_mem _ fun b _ => Subfield.mul_mem _ (gaussField_theta_mem _ b) (gaussField_const_mem _ _)
  obtain ⟨c, ys, hcy, -⟩ := hF.2.2.2 (levelZeroHyperplane₂AtEveryPrime Φ l) hnz
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at h1
    exact zero_ne_one h1
  obtain ⟨i, la, hla⟩ := ((hI.pts (Φ.C 0) _ δ Ch hF).2.1 (levelZeroHyperplane₂AtEveryPrime Φ l) c ys hnz hcy y hy0).2
    ⟨by rw [sum_levelZeroHyperplane_mul₂_atEveryPrime]; exact hH, hS⟩
  have hyj : ∀ j, y j = la * ys i j := fun j => by rw [hla]; rfl
  have hk : ys i j0 ≠ 0 := by
    intro h
    have h2 := hyj j0
    rw [h1, h, mul_zero] at h2
    exact one_ne_zero h2
  have hla' : la = 1 / ys i j0 := eq_one_div_of_mul_eq_one_left (by rw [← hyj, h1])
  intro j
  have h3 : y j = ys i j / ys i j0 := by rw [hyj, hla']; ring
  rw [h3]
  exact isAlgebraicOverSubfield_ratio_of_linearFactor _ c ys _ (chAt_mem_range_map_gaussField _ Ch _ hth) hcy hnz i j j0 hk

end

end AbsoluteGrothendieck.W77.LimitChowForm
