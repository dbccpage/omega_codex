import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Functionals
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.CommutatorReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Relations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Generators.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
variable (p)

theorem exists_operator_eq_form_on_abelianisationKernel_atEveryPrime (hc : RelatorKillerIsCurlAtEveryPrime p) (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V : Subgroup c.F) (hV : Big V)
    (a b : ℕ) (O : Module.End ℂ_[p] (c.F → ℂ_[p])) (hO : IsFiniteOrderOperator p c.ρ V a b O) :
    ∃ (g : ℕ) (α β : Fin g → V) (γ : Fin g × Bool → V)
      (L : Fin g × Bool → Fin g × Bool → Fin g × Bool → Fin g × Bool → (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]),
      Gen p c.ρ V g α β ∧ 2 ≤ g ∧ (∀ r, (γ r : c.F) = gn α β r) ∧ FunctionalFamilyHasOrder c.ρ L a b ∧ CommutatorFunctionalRelations γ (allPiecewisePolynomials c.ρ V b) L ∧
      (∀ n, Van p c.ρ V n b O → FunctionalFamilyVanishesToOrder c.ρ L n b) ∧ ∀ (n : ℕ) (κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]),
        (∀ φ ∈ BidegreeSpan p c.ρ V (TotalAndWeightOneDegreeBelow (n + 1) b), ∀ r s i j, L r s i j φ = κ (commutatorValueOperator γ r s i j φ)) →
        ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow n b), ∀ z ∈ AbelianisationKernel p V,
          O f z = DifferenceContractionEnd (κ ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val) f z := by
  obtain ⟨⟨g, α, β, hG, hg⟩, -⟩ := GeneratorDifferences.generatorsExist_holds_atEveryPrime p B c V hV.1
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have h2 : 2 ≤ g := by have := hV.2; omega
  let γ : Fin g × Bool → V := fun r => ⟨gn α β r, QuadraticFormVanishing.surface_generator_mem r⟩
  have hγ : ∀ r, (γ r : c.F) = gn α β r := fun _ => rfl
  choose Λ hΛ using fun i j => exists_functional_differences_eq_operator hV.1 hG hγ hO _ (commutator_mem_abelianisationKernel p (γ i).2 (γ j).2)
  refine ⟨g, α, β, γ, curlFunctional γ Λ, hG, h2, hγ, curlFunctional_hasOrder_atEveryPrime hC hV.1 hG hγ hO hΛ, curlFunctional_relations_atEveryPrime hC hV.1 hG hγ hO hΛ,
    fun n => vn_functional_of_van_atEveryPrime hC hV.1 hG hγ hΛ, fun n κ hκ f hf => ?_⟩
  obtain ⟨φ, h3, h4⟩ := hc B c V hV.1 g α β hG h2 n b f hf
  exact operator_eq_form_of_commutators_atEveryPrime hC hV.1 hG hγ hO hΛ κ hκ hf φ h3 h4

theorem highVanishingOperatorZero_of_relatorKillerIsCurl_atEveryPrime (hc : RelatorKillerIsCurlAtEveryPrime p) (hA : CommutatorFunctionalAnalyticBoundsAtEveryPrime p) : HighVanishingOperatorZeroAtEveryPrime p := by
  intro B c V hV a b O hO hv j f hf z hz
  obtain ⟨g, α, β, γ, L, hG, h2, hγ, h3, -, h5, h6⟩ := exists_operator_eq_form_on_abelianisationKernel_atEveryPrime p hc B c V hV a b O hO
  have h7 := (hA _ _ c.ρ (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) V hV.1 g α β hG h2 γ hγ a b L h3).1 (h5 _ hv)
  exact h6 j 0 (fun φ hφ r s i j' => h7 _ φ hφ r s i j') f hf z hz

theorem vanishingOperatorIsForm_of_relatorKillerIsCurl_atEveryPrime (hc : RelatorKillerIsCurlAtEveryPrime p) (hA : CommutatorFunctionalAnalyticBoundsAtEveryPrime p) : VanishingOperatorIsFormAtEveryPrime p := by
  intro B c V hV a b O hO hv
  obtain ⟨g, α, β, γ, L, hG, h2, hγ, h3, h4, h5, h6⟩ := exists_operator_eq_form_on_abelianisationKernel_atEveryPrime p hc B c V hV a b O hO
  obtain ⟨κ, k1, k2⟩ := (hA _ _ c.ρ (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) V hV.1 g α β hG h2 γ hγ a b L h3).2 (h5 _ hv) h4
  refine ⟨_, ⟨fun m hm => ?_, fun d hd m hm => k1 d hd _ hm⟩, h6 (a + 2) κ k2⟩
  rw [LinearMap.comp_apply, show LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val m = 0 from
    funext fun v : V => hm v v.2, map_zero]

end

end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
