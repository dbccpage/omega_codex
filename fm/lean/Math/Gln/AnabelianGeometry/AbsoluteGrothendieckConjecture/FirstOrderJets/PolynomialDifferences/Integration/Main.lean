import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Integration.Extension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Integration.BoundedPrimitive
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] [IsTopologicalGroup F] {V : Subgroup F}

end

theorem int_of (hMAG : SenOperatorOnFunctions.MagnusExpansion p) (hQF : BidegreeSpanBasicFacts p) : FreeOnDifferentials p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC V hN hVo R b hb D hD hL
  refine ⟨fun e he he1 hr hq => int_first p H0 F ρ hC V hN hVo R b hb hMAG hQF D hD hL e he he1 hr hq,
    fun u u' hu hu' => ?_⟩
  obtain ⟨-, hcont, -⟩ := hQF H0 F ρ hC V hN hVo
  obtain ⟨h0, hc, h1, hs, hbd⟩ := exists_bounded_primitive_on_subgroup p H0 F ρ hC V hN hVo R b hb hMAG hQF D hD u hu
  have hr : ∀ r, dy p V (int_h p V h0 u') ((b r : V) : F) = u r := fun r => by
    rw [int_h_r]; funext v; exact hs r v
  have hq : ∀ q : F ⧸ V, q.out ∉ V → dy p V (int_h p V h0 u') q.out = u' q :=
    fun q ho => int_h_q p hN h0 u' q ho
  have hcF : Continuous (int_h p V h0 u') :=
    int_h_cont p hN hVo h0 u' hc fun q => hcont D _ (hu' q)
  have h1F : int_h p V h0 u' 1 = 0 := by
    have := int_h_mem p h0 u' 1
    simpa [h1] using this
  refine ⟨int_h p V h0 u', int_first p H0 F ρ hC V hN hVo R b hb hMAG hQF D hD hL _ hcF h1F
      (fun r => by rw [hr]; exact hu r) (fun q ho => by rw [hq q ho]; exact hu' q), hr, hq, ?_⟩
  intro C hC0 hur hu'q y
  exact int_h_norm p h0 u' C hC0 (hbd C hC0 hur) hu'q y

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
