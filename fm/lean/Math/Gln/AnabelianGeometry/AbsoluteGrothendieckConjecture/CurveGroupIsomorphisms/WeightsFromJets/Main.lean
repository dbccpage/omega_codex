import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.WeightsFromJets.HodgeTateJetsWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateJetWeights

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.WeightsFromJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
variable (p : ℕ) [Fact p.Prime]

theorem weightConditionFromJets_holds₂ : WeightConditionFromJets p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x U hΓ hπ hs h1 h3 hP hMk hN
  refine ⟨weight_hypotheses_of_hodgeTateJetHypothesesAt p largest_proL_quotient_holds (openSubgroupProPQuotientType_holds p) (PuncturedLineInertia.proPPadicPowers_holds₂ p) (HodgeTateJetWeights.allMarked_metabelianJets p) hp π α β x U hπ h1 h3 hP hMk hN, fun hH => ?_⟩
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, n1, α1, β1, y, cb, tb, hQ, hL, hI, hM, a1, a2, a3⟩ :=
    weakHypothesesSuffice_holds p hp Γ E π g n α β x U hΓ hπ hs h1 h3 hP hMk hN hH
  have hQ' := hQ
  obtain ⟨-, -, q3, q4, q5, -, -, -, -, q10⟩ := hQ'
  have := TowerChain.as_cpt p hπ
  have := TowerChain.as_cpt p q4
  have hpro : SecondMomentDistributions.ProP p π1.ker := ((largest_proL_quotient_holds p π.ker U hN.1).2 π1.ker q q10).1
  obtain ⟨ρ, b1, b2, b3, -, b5, -⟩ := CrossedProductExtension.inertia_section_exists p hp Γ1 E1 π1 g1 n1 α1 β1 y ⟨0, hM.1⟩ q3 q4 q5 hpro hM a1 a2 a3
  exact ⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, n1, y, cb, tb, ρ,
    hQ, hL, hI, b1, b2.1.2.2.2.2.2, (HodgeTateJetWeights.jetWeights_iffWeightsMetabelian p _ _ ρ g1 n1 α1 β1 y b2 _ b5).2 b3, a3⟩

end AbsoluteGrothendieck.CurveGroupIsomorphisms.WeightsFromJets
