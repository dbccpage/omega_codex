import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CrossedHomomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.JetFunctionals
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CrossedHomomorphisms.Derivative

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem jetSpacesBasicFacts_holds_atEveryPrime : JetSpacesBasicFactsAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC T hT W hW
  have p2 := hC.1.1
  obtain ⟨V, j, hV, hVo, polarization_condition⟩ := hW.pol
  have hWn : ∀ m ∈ W, m ∈ Fn p (ac p ρ) := fun m hm => ((U.poly_difference_finite_dim_atEveryPrime p H0 F ρ hC T hT V hV hVo j).1 m (polarization_condition m hm)).1
  obtain ⟨hfn, S, hS, hSe⟩ := U.poly_difference_finite_dim_atEveryPrime p H0 F ρ hC T hT V hV hVo (j + 1)
  have hEn : ∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ) := fun f hf => (hfn f (mem_pol_succ_of_differencesInSpace polarization_condition hf)).1
  have hTE : ∀ f ∈ DifferencesInSpace p W, T f ∈ DifferencesInSpace p W := fun f hf =>
    ⟨(hfn f (mem_pol_succ_of_differencesInSpace polarization_condition hf)).2.1.1, (hfn f (mem_pol_succ_of_differencesInSpace polarization_condition hf)).2.2 hf.2.1, T_dif_atEveryPrime p2 hT hW hWn hEn hf⟩
  obtain ⟨R, b, hb⟩ := hC.1.2.2.2.1
  have hP := hC.1.2.2.1
  refine ⟨⟨differencesInSpaceSubmodule W, Submodule.finiteDimensional_of_le (S₂ := S) fun f hf => ?_, rfl⟩,
    fun f hf => ⟨hEn f hf, hTE f hf, fun hN => CuspsJetsWeights.kil_senOperator_apply_atEveryPrime p2 hN hT (hEn f hf)⟩,
    fun Φ hΦ => ⟨crossedHom_apply_mem_differencesInSpace hW hΦ, fun m => ?_, adjoint_operator_crossedHom_atEveryPrime p2 hT hW hWn hEn hΦ⟩,
    fun f hf => mem_span_crossedHom_values (s := fun r => (b r : F)) (MagnusCoordinates.eq_univ_of_isClosed_of_mul_right_mem p hP hb) hW (JetDuality₂.continuousPrescribedDifferences_holds F R b hP hb) hf⟩
  · have := mem_pol_succ_of_differencesInSpace polarization_condition hf
    rw [← hSe] at this
    exact this
  · exact (hTE _ (crossedHom_apply_mem_differencesInSpace hW hΦ m)).1.sub (hΦ.1 (T.restrict hW.st m))

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
