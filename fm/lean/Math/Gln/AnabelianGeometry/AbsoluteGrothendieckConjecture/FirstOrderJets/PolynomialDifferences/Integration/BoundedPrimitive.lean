import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.SolutionOnSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.MagnusUltrametricBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_bounded_primitive_on_subgroup (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hC : Ctx p ρ)
    (V : Subgroup F) (hN : V.Normal) (hVo : IsOpen (V : Set F)) (R : ℕ) (b : Fin R → (⊤ : Subgroup V))
    (hb : IsFreeProPBasis p ⊤ R b) (hMAG : SenOperatorOnFunctions.MagnusExpansion p) (hQF : BidegreeSpanBasicFacts p) (D : Set (ℕ × ℕ)) (hD : D.Finite)
    (u : Fin R → V → ℂ_[p]) (hu : ∀ r, u r ∈ BidegreeSpan p ρ V D) :
    ∃ h0 : V → ℂ_[p], Continuous h0 ∧ h0 1 = 0 ∧ (∀ r v, h0 (v * (b r : V)) - h0 v = u r v) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ r v, ‖u r v‖ ≤ C) → ∀ v, ‖h0 v‖ ≤ C := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨-, hcont, -, -, -, -, hdif, -⟩ := hQF H0 F ρ hC V hN hVo
  have hP : ProP p V := (hC.2.2 V hVo).1
  have hact : isJointlyContinuousAction p H0 V (1 : H0 →* MulAut V) := by
    show Continuous fun q : H0 × V => (1 : H0 →* MulAut V) q.1 q.2
    simpa using continuous_snd
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H0 V (1 : H0 →* MulAut V) R b
    ⟨hC.1.1, hC.1.2.1, hP, hb, hact⟩
  set j := hD.toFinset.sup (fun d : ℕ × ℕ => d.1 + d.2)
  have hDJ : BidegreeSpan p ρ V D ≤ BidegreeSpan p ρ V (TotalDegreeBelow (j + 1)) := by
    refine Submodule.span_mono ?_
    rintro h ⟨d, hd, hm⟩
    refine ⟨d, ?_, hm⟩
    have := Finset.le_sup (f := fun d : ℕ × ℕ => d.1 + d.2) (hD.mem_toFinset.mpr hd)
    show d.1 + d.2 < j + 1
    omega
  have hmag := hMAG V R b hP hb
  have hexp : ∀ r v, u r v = ∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) (u r) * padicIntToComplexPadic p (μ v s.1) :=
    fun r v => (hmag.2.2 μ hμ j).1 (u r) (hcont _ _ (hu r)) (fun l hl => hdif (j + 1) _ (hDJ (hu r)) l hl) v
  have hc : Continuous fun v => int_H p b μ u j v - int_H p b μ u j 1 :=
    (int_H_cont p hμ u j).sub continuous_const
  have hs : ∀ r v, (fun v => int_H p b μ u j v - int_H p b μ u j 1) (v * (b r : V)) -
      (fun v => int_H p b μ u j v - int_H p b μ u j 1) v = u r v := by
    intro r v
    simp only
    rw [← int_H_step p hμ u j hexp r v]; ring
  have h1 : (fun v => int_H p b μ u j v - int_H p b μ u j 1) 1 = 0 := sub_self _
  exact ⟨_, hc, h1, hs, fun C hC0 hu' => int_bound p _ u hc h1 hs hmag.1 C hC0 hu'⟩

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
