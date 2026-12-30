import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Frame.PolynomialsBySupport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Frame.WeightBasis
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem frame_of (hE : AuxiliaryIntermediateStatement p) (hW : WeightVectorIsEigenvector p) (hF : PolyDifferenceFiniteDim p) (hM : SenOperatorOnFunctions.MagnusExpansion p) : FrameExists p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC V hVn hV
  obtain ⟨H, R, x, w, hHo, hH0, hK, hx, hsp, hli⟩ := frame_basis p ρ hM hC V hV
  have hHw : ∀ k : ℕ, ∀ φ ∈ WeightHomsKillingCusps p ρ V (k : ℤ), ∃ a : Fin R → ℂ_[p], (∀ i, w i ≠ k → a i = 0) ∧
      φ = ∑ i, a i • x i := by
    intro k φ hφ
    obtain ⟨a, ha, he⟩ := weightHom_eq_sum_basis_of_weight p ρ hE hW hF hC V hVn hV hHo hH0 hK (fun i => (hx i).2) hsp.2 hli k φ hφ
    exact ⟨a, fun i hi => ha i (by exact_mod_cast hi), he⟩
  exact ⟨H, R, x, w, hHo, hH0, hK, hx, hsp,
    fun Φ hΦ => frame_alg_indep p x (fun i => (hx i).2.1) hli Φ hΦ,
    fun D h => mem_bidegreeSpan_iff_exists_mvPolynomial p ρ x w hHo hH0 hx hsp.1 hHw D h⟩
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
