import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.KoszulHomology.GeneratorDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂ AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan CtxAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] {V : Subgroup F} {g : ℕ} (α β : Fin g → V)
local notation "ab" => Abelianization.of
variable [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
variable {α β}

theorem exists_functional_of_closed_differences_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (j b : ℕ)
    {n : Fin g × Bool → Abelianization V → ℂ_[p]} (hn : ∀ i, n i ∈ abelianBidegreePolynomials ρ V (TotalAndWeightOneDegreeBelow j b))
    (h0 : ∑ i, translationAction _ _ (koszulRelatorCoordinate p α β i) (n i) = 0) :
    ∃ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), ∀ i (v : V), n i (ab v) = f (v * gn α β i) - f v := by
  classical
  obtain ⟨hfin, hcont, -, htr, -⟩ := FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p H0 F ρ hC V hV.1 hV.2.1
  have hx : ∀ (h : V → ℂ_[p]) (v : V), xt p V 1 h v = h v := fun h v => by simp [xt]
  obtain ⟨f, hc, h1, hk, hd, hy, -⟩ := hG.cr (fun r => xt p V 1 fun v => n r (ab v))
    (fun r => (continuous_extendByZero p V hV.2.1 1 (hcont _ _ (hn r))).continuousOn)
    (fun r w hw z hz => by
      refine (hx _ (⟨w, hw⟩ * ⟨z, hV.2.2 hz⟩)).trans (Eq.trans ?_ (hx _ ⟨w, hw⟩).symm)
      rw [map_mul, mul_comm, ← map_mul]
      exact polynomial_apply_kernel_mul p ρ (hn r) _ _ (mem_abelianisationKernel_of_mem_N p hV.2.2 hz))
    fun w hw => by rw [fox_eq_sum_act_apply_ab α β (n := n) (fun r v => hx _ v) ⟨w, hw⟩, h0]; rfl
  have e : ∀ i (v : V), n i (ab v) = f (v * gn α β i) - f v := fun i v => ((hd i v v.2).trans (hx _ v)).symm
  have lo : IsLowerSet (TotalAndWeightOneDegreeBelow j b) := fun a b h ha => ⟨lt_of_le_of_lt (add_le_add h.1 h.2) ha.1, lt_of_le_of_lt h.2 ha.2⟩
  have := hfin (TotalAndWeightOneDegreeBelow j b) (((Set.finite_Iio j).prod (Set.finite_Iio j)).subset fun d hd =>
    ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hd.1, lt_of_le_of_lt (Nat.le_add_left _ _) hd.1⟩)
  have hV' : ∀ y ∈ V, dy p V f y ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j b) := fun y hy =>
    (hG.den {y | y ∈ V ∧ dy p V f y ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j b)} ((V.isClosed_of_isOpen hV.2.1).inter
      ((Submodule.closed_of_finiteDimensional _).preimage (continuous_pi fun w =>
        (hc.comp (continuous_const.mul continuous_id)).sub continuous_const)))
      ⟨V.one_mem, by
        rw [show dy p V f 1 = 0 from funext fun w => by simp [dy]]
        exact zero_mem _⟩
      (fun w hw r => ⟨V.mul_mem hw.1 (b_coe α β r ▸ (surfaceGenerator α β r).2), by
        convert add_mem (htr _ lo _ (hn r) ⟨w, hw.1⟩) hw.2 using 1
        funext v
        simp only [dy, Pi.add_apply, LinearMap.funLeft_apply, e, Subgroup.coe_mul, mul_assoc]
        ring⟩)
      (fun w hw z hz => ⟨V.mul_mem hw.1 (hV.2.2 hz), by
        convert hw.2 using 1
        funext v
        simp only [dy, ← mul_assoc, hk _ z hz]⟩) y hy).2
  refine ⟨f, ⟨⟨hc, h1, fun y => ?_⟩, hk⟩, e⟩
  obtain ⟨v0, hv0, e0⟩ := hy y
  convert hV' v0 hv0 using 1
  funext v
  simp only [dy, e0 v v.2]

end

end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
