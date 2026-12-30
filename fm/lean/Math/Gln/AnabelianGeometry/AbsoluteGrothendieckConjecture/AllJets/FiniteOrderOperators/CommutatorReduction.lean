import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Relations

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}

variable {n a b : ℕ} {g : ℕ} {α β : Fin g → V} {γ : Fin g × Bool → V} {O : Module.End ℂ_[p] (F → ℂ_[p])}
  {Λ : Fin g × Bool → Fin g × Bool → (Fin g × Bool → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem sum_sum_curlComponent (φ : Fin g × Bool → Fin g × Bool → V → ℂ_[p]) (h : ∀ r s, φ s r = -φ r s) (t : Fin g × Bool) :
    ∑ r, ∑ s, curlComponent γ r s t (φ r s) = (2 : ℂ_[p]) • ∑ s, relatorCoordinate γ s (φ t s) := by
  simp only [curlComponent_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, h t, map_neg, Finset.sum_neg_distrib, two_smul, sub_neg_eq_add]

theorem operator_eq_form_of_commutators (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r)
    (hO : IsFiniteOrderOperator p ρ V a b O) (hΛ : IsCommutatorValueFamily ρ b γ O Λ) (κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hκ : ∀ φ ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (n + 1) b), ∀ r s i j, curlFunctional γ Λ r s i j φ = κ (commutatorValueOperator γ r s i j φ))
    {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow n b)) (φ : Fin g × Bool → Fin g × Bool → F → ℂ_[p])
    (h1 : ∀ r s, (fun v : V => φ r s v) ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (n + 1) b) ∧ φ s r = -φ r s)
    (h2 : ∀ r, ∀ w ∈ V, f (w * gn α β r) - f w = ∑ s, rho α β s (φ r s) w) :
    ∀ z ∈ AbelianisationKernel p V, O f z = DifferenceContractionEnd (κ ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val) f z := by
  set κ' : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := κ ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val with hκ'
  have hS : SupportedInBidegrees p ρ V Set.univ κ' := ⟨fun m hm => by
    rw [hκ', LinearMap.comp_apply, show LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val m = 0 from
      funext fun v : V => hm v v.2, map_zero], fun _ hd => absurd (Set.mem_univ _) hd⟩
  have hL := FunctionalWeights.lf_mem_SK hC hV.1 hV.2.1 hS (FunctionalWeights.dg_subset_dj n b) (fun d1 _ d2 hd => isLowerSet_bidegree_bound n b le_add_self hd) hf
  have hl := lev_sk hf 0
  obtain ⟨o1, o2, o3⟩ := hO.add n 0 f hl
  have h3 : ∀ t, differencesAlongGenerators γ f t = ∑ s, relatorCoordinate γ s fun v : V => φ t s v := fun t => by
    funext w
    rw [generatorDifference_apply, hγ, h2 t w w.2, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ⟨i, c⟩ _ => ?_
    have ha : (γ (i, false) : F) = α i := hγ _
    have hb : (γ (i, true) : F) = β i := hγ _
    cases c <;> simp [rho, relatorCoordinate, generatorDifference, rightTranslationEnd, ha, hb]
  have hd : ∀ t, differencesAlongGenerators γ f t ∈ piecewisePolynomials ρ V 0 (TotalAndWeightOneDegreeBelow n b) := fun t => piecewisePolynomial_of_mem_QQ (isLowerSet_bidegree_bound n b) (hf.1.2.2 (γ t)) 0
  intro z hz
  refine sub_eq_zero.1 (hG.kg (fun z => O f z - DifferenceContractionEnd κ' f z) (o1.sub hL.1.1.continuousOn) (fun z hz z' hz' => ?_)
    (fun m hm => ?_) (fun w hw i j => ?_) z hz)
  · rw [o2 z hz z' hz', map_mul_of_mem_abelianisationKernel p ρ hL.1 hz]; ring
  · have := hL.2 1 m hm
    rw [one_mul, hL.1.2.1] at this
    rw [o3 m hm, this, sub_self]
  · rw [← hγ, ← hγ, sub_eq_zero, ← (hΛ i j 0 n f hl).2 ⟨w, hw⟩]
    set W : V := ⟨w, hw⟩
    let ψ : Fin g × Bool → Fin g × Bool → V → ℂ_[p] := fun r s => leftTranslate W fun v : V => φ r s v
    have hψ : ∀ r s, ψ r s ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (n + 1) b) := fun r s => by
      rw [show ψ r s = _ from leftTranslate_eq_rightTranslationEnd (piecewisePolynomial_of_mem_QQ (isLowerSet_bidegree_bound _ b) (h1 r s).1 0) W]
      exact translate_mem_bidegreeSpan_of_isLowerSet p ρ V _ (isLowerSet_bidegree_bound _ b) (h1 r s).1 W
    have h4 : ∀ t, ∑ r, ∑ s, curlComponent γ r s t (ψ r s) = (2 : ℂ_[p]) • leftTranslate W (differencesAlongGenerators γ f t) := fun t => by
      have := sum_sum_curlComponent (γ := γ) (fun r s (v : V) => φ r s v) (fun r s => by rw [(h1 r s).2]; rfl) t
      rw [← h3] at this
      funext u
      simpa only [ψ, curlComponent_leftTranslate, Finset.sum_apply, leftTranslate, Pi.smul_apply] using congrFun this (W * u)
    have h5 : (2 : ℂ_[p]) • Λ i j (fun r => leftTranslate W (differencesAlongGenerators γ f r)) = ∑ r, ∑ s, curlFunctional γ Λ r s i j (ψ r s) := by
      simp only [curlFunctional_apply, ← map_sum, ← map_smul]
      congr 1
      funext t
      simp only [Finset.sum_apply, h4, Pi.smul_apply]
    simp only [hκ _ (hψ _ _), commutatorValueOperator, LinearMap.sub_apply, Module.End.mul_apply, ← map_sum, Finset.sum_sub_distrib,
      h4, map_smul, ← smul_sub, S_D] at h5
    rw [smul_right_injective _ (two_ne_zero (α := ℂ_[p])) h5, leftTranslate_eq_rightTranslationEnd (operatorD_mem_piecewisePolynomial γ i (hd j)), leftTranslate_eq_rightTranslationEnd (operatorD_mem_piecewisePolynomial γ j (hd i))]
    refine congrArg κ (funext fun u => ?_)
    have hc := commutator_mem_abelianisationKernel p (γ i).2 (γ j).2
    have a1 := map_mul_of_mem_abelianisationKernel p ρ hf.1 (conj_mem_abelianisationKernel p hc (u * W).2) (u * w * γ j * γ i)
    have a2 := map_mul_sub_eq_map_conj p ρ hf.1 (conj_mem_abelianisationKernel p hc hw) u.2
    have e1 : ((u * W : V) : F) * cm (γ i : F) (γ j) * ((u * W : V) : F)⁻¹ * (u * w * γ j * γ i) = u * w * γ i * γ j := by
      show (u : F) * w * _ * ((u : F) * w)⁻¹ * _ = _
      simp only [cm]; group
    have e2 : ((u * W : V) : F) * cm (γ i : F) (γ j) * ((u * W : V) : F)⁻¹ =
        u * (w * cm (γ i : F) (γ j) * w⁻¹) * (u : F)⁻¹ := by
      show (u : F) * w * _ * ((u : F) * w)⁻¹ = _
      group
    rw [e1, e2] at a1
    show f (u * w * γ i * γ j) - f (u * w * γ i) - (f (u * w * γ j) - f (u * w)) -
      (f (u * w * γ j * γ i) - f (u * w * γ j) - (f (u * w * γ i) - f (u * w))) =
        f (u * (w * cm (γ i : F) (γ j) * w⁻¹)) - f u
    linear_combination a1 - a2

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
