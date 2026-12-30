import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan)
variable (p : ℕ) [Fact p.Prime]

theorem dg_self_eq_dj (j : ℕ) : TotalAndWeightOneDegreeBelow j j = TotalDegreeBelow j := by
  ext d
  simp only [TotalAndWeightOneDegreeBelow, TotalDegreeBelow, Set.mem_ofPred_eq]
  omega

theorem quotientBidegreeFunctionals_mono {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (V : Subgroup F) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') : QuotientBidegreeFunctionals p ρ V D ⊆ QuotientBidegreeFunctionals p ρ V D' := by
  rintro f ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨⟨h1, h2, fun y => Submodule.span_mono ?_ (h3 y)⟩, h4⟩
  rintro m ⟨d, hd, hm⟩
  exact ⟨d, h hd, hm⟩

theorem py_anti {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (T : Module.End ℂ_[p] (F → ℂ_[p])) (l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (V : Subgroup F) {D D' : Set (ℕ × ℕ)}
    (h : D ⊆ D') : ExistsNilpotentPartFormula p ρ T l V D' → ExistsNilpotentPartFormula p ρ T l V D :=
  fun ⟨y, h1, h2⟩ => ⟨y, h1, fun f hf => h2 f (quotientBidegreeFunctionals_mono p ρ V h hf)⟩

theorem allJetsFromDepthThree_of_filtrationToAllJets (hG : GenericOrGeneratorStatement p) (hL : DirectionExistsInnerModSquare p) (hH : HP_Cut p) (hD : DescentStep₂ p) (hS : SquarefreeAnnihilatorOnKernel p)
    (hV : VanishingOnLevels p) (hO : TwoOperatorsStep p) (hA : HighVanishingOperatorZero p) (hB : VanishingOperatorIsForm p) (hK : DegreeTwoFormVanishes p) (hK3 : DegreeThreeFormVanishes p)
    (h4 : DepthFourInner p) (hF : AuxiliaryFinalStatement p) : AllJetsFromDepthThree p := by
  intro B c T hT h3
  obtain ⟨l, hl, h2⟩ := hL B c T hT h3
  have all : ∀ j b : ℕ, (∀ V : Subgroup c.F, Big V → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow j b)) →
      ∀ V : Subgroup c.F, IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow j b) := by
    intro j b h V hV
    obtain ⟨V', hb, hle⟩ := (hG B c V hV).2
    obtain ⟨y, hy⟩ := h V' hb
    exact ⟨y, hD B c T hT l hl V V' hV hb.1 hle y j b hy⟩
  have up : ∀ j b n : ℕ, (∀ V : Subgroup c.F, Big V → KillsKernelOnBidegrees p c.ρ V (TotalAndWeightOneDegreeBelow (j + 1) b) (PP (T - DifferenceContractionEnd l) n)) →
      ∀ V : Subgroup c.F, IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow j b) := fun j b n h =>
    all j b fun V hb => hH B c T hT l hl V hb j b (hS B c T hT l hl V hb.1 _ b n (h V hb))
  have p21 : ∀ V : Subgroup c.F, IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow 2 1) := fun V hV' =>
    py_anti p c.ρ T l V (fun d hd => hd.1) (h2 V hV')
  have k1 : ∀ V : Subgroup c.F, Big V → Kap p c.ρ V 2 1 (PP (T - DifferenceContractionEnd l) 2) := fun V hb =>
    hB B c V hb 2 1 _ (hO B c T hT l hl V hb.1).1 (hV B c T hT l hl 2 1 p21 V hb.1)
  have p31 := up 3 1 2 (hK B c T hT l hl h2 k1)
  have z1 : ∀ (j : ℕ) (V : Subgroup c.F), Big V → KillsKernelOnBidegrees p c.ρ V (TotalAndWeightOneDegreeBelow j 1) (PP (T - DifferenceContractionEnd l) 2) := fun j V hb =>
    hA B c V hb 2 1 _ (hO B c T hT l hl V hb.1).1 (hV B c T hT l hl 3 1 p31 V hb.1) j
  have p1 : ∀ (j : ℕ) (V : Subgroup c.F), IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow j 1) := fun j => up j 1 2 (z1 (j + 1))
  have o2 : ∀ V : Subgroup c.F, IsOpenNormalOverN V → IsFiniteOrderOperator p c.ρ V 3 2 (PP (T - DifferenceContractionEnd l) 3) := fun V hV' =>
    (hO B c T hT l hl V hV').2 fun j => hV B c T hT l hl j 1 (p1 j) V hV'
  have p32 := all 3 2 fun V hb => h4 B c T hT l hl V hb (h2 V hb.1) (p1 4 V hb.1)
  have p42 := up 4 2 3 fun V hb => hK3 B c T hT l hl V hb (z1 5 V hb)
    (hB B c V hb 3 2 _ (o2 V hb.1) (hV B c T hT l hl 3 2 p32 V hb.1))
  have p2 : ∀ (j : ℕ) (V : Subgroup c.F), IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow j 2) := fun j => up j 2 3 fun V hb =>
    hA B c V hb 3 2 _ (o2 V hb.1) (hV B c T hT l hl 4 2 p42 V hb.1) (j + 1)
  refine ⟨l, hl, fun V hV' => ?_⟩
  obtain ⟨V', hb, hle⟩ := (hG B c V hV').2
  obtain ⟨y, hy⟩ := hF B c T hT l hl V' hb fun j => p2 j V' hb.1
  exact ⟨y, fun j => dg_self_eq_dj j ▸ hD B c T hT l hl V V' hV' hb.1 hle y j j (hy j)⟩

end AbsoluteGrothendieck.DepthThreeToAllJets
