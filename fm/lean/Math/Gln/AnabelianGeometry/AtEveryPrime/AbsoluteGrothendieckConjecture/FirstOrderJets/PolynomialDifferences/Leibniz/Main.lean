import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Leibniz.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Leibniz.OperatorStability


namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem directional_leibniz_rule_of_atEveryPrime (hEXT : SenOperatorOnFunctionsExistsAtEveryPrime p) (hALG : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hWT : WeightVectorIsEigenvectorAtEveryPrime p) (hsenEquivariant : SenOperatorEquivarianceAtEveryPrime p)
    (hpolyDiffFiniteDim : PolyDifferenceFiniteDimAtEveryPrime p) (hframeExists : FrameExistsAtEveryPrime p) (hQF : BidegreeSpanBasicFactsAtEveryPrime p) : DirectionalLeibnizRuleAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC T hT V hVn hVo j
  have p2 : 2 ≤ p := hC.1.1
  obtain ⟨H, R, x, w, hFr⟩ := hframeExists H0 F ρ hC V hVn hVo
  choose c hc using fun s => exists_sum_eval_eq_coeff p (boundedExponents R j) x hFr.2.2.2.2.2.1 s
  obtain ⟨-, -, -, -, -, -, -, hxt, hSP, -⟩ := hQF H0 F ρ hC V hVn hVo
  have hFin : ∀ m, ∀ f ∈ Pol p V m, f ∈ Fn p (ac p ρ) ∧ T f ∈ Pol p V m ∧ (f 1 = 0 → T f 1 = 0) :=
    fun m => (hpolyDiffFiniteDim H0 F ρ hC T hT V hVn hVo m).1
  have hW : ∀ f ∈ Fn p (ac p ρ), ∀ k : ℤ, WtA p (ac p ρ) H k f → T f = (k : ℂ_[p]) • f :=
    fun f hf k hk => hWT p2 F (ac p ρ) T hT f hf H k hFr.1 hk
  have hAlg := (hALG p2 F (ac p ρ) T hT).1
  obtain ⟨h1, h2⟩ := senOperator_stable_of_leibniz_atEveryPrime p hFr j c hc hVn T hT hFin (fun m h hh => hxt m h hh 1) (hSP j) hW hAlg
    hEXT hALG hsenEquivariant p2
  refine ⟨R, w, fun i => translationDifferenceCombination p (c (Finsupp.single i 1)), fun i => (hFr.2.2.2.1 i).1, ?_, h2, ?_⟩
  · intro D hD f hf
    exact ⟨h1 D hD f hf, fun i => translationCombination_mem_polyDifference_shift p hFr j c hc D hD f hf i⟩
  · intro A D f hf hL hD
    exact mem_polyDifference_of_translationCombination_mem p hFr j c hc A D f hf hL hD

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
