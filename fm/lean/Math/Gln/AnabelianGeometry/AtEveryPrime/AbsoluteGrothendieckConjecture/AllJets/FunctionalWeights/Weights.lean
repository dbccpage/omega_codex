import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.Weights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.HomomorphismWeights

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
open AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
variable (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F)) (hA : TlA p ρ T V)
include hC hT hV hVo hA

theorem derivative_sq_sub_derivative_eq_zero_atEveryPrime {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1)) (v : V) : T (T f) v - T f v = 0 := by
  obtain ⟨φ0, h0, φ1, h1, e⟩ := exists_weight_decomp_of_mem_homsKillingCusps_atEveryPrime hC hV hVo (restrict_mem_Hm_of_mem_SK (dg_self_eq_dj 1 ▸ hf))
  have e1 := derivative_eq_weightOne_part_atEveryPrime hC hT hV hVo h0 h1 (finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo (hA.st 1 1 f hf).2.1) fun v => congrFun e v
  rw [derivative_eq_weight_mul_atEveryPrime hC hT hV hVo h1 (finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo (hA.st 1 1 _ (hA.st 1 1 f hf).1).2.1) e1, e1]
  simp

theorem eq_zero_of_eigenvalue_ne_zero_ne_one_atEveryPrime {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1)) {k : ℂ_[p]} (hk : f ∈ T.maxGenEigenspace k)
    (h0 : k ≠ 0) (h1 : k ≠ 1) : f = 0 := by
  have hg := sub_smul_mem_quotientBidegreeFunctionals p hA 1 1 (hA.st 1 1 _ (hA.st 1 1 f hf).1).1 (hA.st 1 1 f hf).1 1
  rw [one_smul] at hg
  have hz : T (T (T f) - T f) = 0 := killsQuotientFunctions_holds_atEveryPrime p H0 F ρ hC T hT V hV hVo _ fun v hv y => by
    rw [dg_self_eq_dj] at hg
    rw [functional_degree_one_mul_eq_add hg ⟨v, hv⟩ y, Pi.sub_apply, derivative_sq_sub_derivative_eq_zero_atEveryPrime hC hT hV hVo hA hf, zero_add]
  have hTk : T f ∈ T.maxGenEigenspace k := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) k hk
  have h2 : T f - f = 0 := eq_zero_of_mem_maxGenEigenspace_of_ne T h0 (sub_mem hTk hk)
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simpa [pow_two] using hz⟩)
  exact eq_zero_of_mem_maxGenEigenspace_of_ne T h1 hk ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using h2⟩)

theorem exists_eigenvalue_eq_natCast_le_bounds_atEveryPrime (j : ℕ) : ∀ (b : ℕ) (k : ℂ_[p]), ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), f ∈ T.maxGenEigenspace k → f ≠ 0 →
    ∃ n : ℕ, n ≤ b ∧ n ≤ j ∧ k = n := by
  obtain ⟨H, R, x, w, hFr, κ, hκ, hco⟩ := hA.coef
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b k f hf hk hne
  by_cases hex : ∃ s : Fin R →₀ ℕ, 0 < (exponentBidegree w s).1 + (exponentBidegree w s).2 ∧ DifferenceContractionEnd (κ s) f ≠ 0
  · obtain ⟨s, hs, h0⟩ := hex
    have hm := ((hA.st j b f hf).2.2.2 ((exponentBidegree w s).1 + (exponentBidegree w s).2) (κ s)
      (supportedInBidegrees_mono p ρ (hκ s) (by rintro _ rfl; exact Nat.le_refl _))).2 (exponentBidegree w s).2
      (supportedInBidegrees_mono p ρ (hκ s) (by rintro _ rfl; exact Nat.le_refl _))
    have hpos : 0 < j - ((exponentBidegree w s).1 + (exponentBidegree w s).2) ∧ 0 < b - (exponentBidegree w s).2 := by
      by_contra hn
      exact h0 (auxiliary_zero_case (fun d hd => by have := hd.1; have := hd.2; omega) hm)
    obtain ⟨n, h1, h2, h3⟩ := ih _ (by omega) _ _ _ hm
      (leftAction_mem_maxGenEigenspace_sub hA (supportedInBidegrees_mono p ρ (hκ s) (by rintro _ rfl; rfl)) hf hk) h0
    exact ⟨n + (exponentBidegree w s).2, by omega, by omega, by push_cast; linear_combination h3⟩
  · have h1 : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1) := by
      refine ⟨⟨hf.1.1, hf.1.2.1, fun y => ?_⟩, hf.2⟩
      obtain ⟨Φ, -, h2⟩ := exists_mvPolynomial_eq_difference p hFr f hf.1 y
      refine (hFr.2.2.2.2.2.2 _ _).2 ⟨Φ, fun s hs => ?_, h2⟩
      by_contra hn
      refine hex ⟨s, ?_, fun h => CompatibilityTheory.MvPolynomial.mem_support_iff.1 hs ?_⟩
      · by_contra h
        exact hn ⟨by omega, by omega⟩
      · rw [← hco s Φ (fun u => f (u * y) - f u) h2]
        exact congrFun h y
    have hpos : 0 < j ∧ 0 < b := by
      by_contra hn
      exact hne (auxiliary_zero_case (fun d hd => by have := hd.1; have := hd.2; omega) hf)
    by_cases k0 : k = 0
    · exact ⟨0, by omega, by omega, by simpa using k0⟩
    by_cases k1 : k = 1
    · exact ⟨1, by omega, by omega, by simpa using k1⟩
    exact (hne (eq_zero_of_eigenvalue_ne_zero_ne_one_atEveryPrime hC hT hV hVo hA h1 hk k0 k1)).elim

theorem mem_quotientBidegreeFunctionals_succ_of_maxGenEigenspace_atEveryPrime (j k : ℕ) (f : F → ℂ_[p]) (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j)) (hk : f ∈ T.maxGenEigenspace (k : ℂ_[p])) :
    f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j (k + 1)) := by
  obtain ⟨H, R, x, w, hFr, κ, hκ, hco⟩ := hA.coef
  refine ⟨⟨hf.1.1, hf.1.2.1, fun y => ?_⟩, hf.2⟩
  obtain ⟨Φ, h1, h2⟩ := exists_mvPolynomial_eq_difference p hFr f hf.1 y
  refine (hFr.2.2.2.2.2.2 _ _).2 ⟨Φ, fun s hs => ⟨h1 s hs, ?_⟩, h2⟩
  rw [← dg_self_eq_dj] at hf
  obtain ⟨n, -, -, h3⟩ := exists_eigenvalue_eq_natCast_le_bounds_atEveryPrime hC hT hV hVo hA _ _ _ _
    ((hA.st j j f hf).2.2.2 0 (κ s) (supportedInBidegrees_mono p ρ (hκ s) fun _ _ => Nat.zero_le _)).1
    (leftAction_mem_maxGenEigenspace_sub hA (a := (exponentBidegree w s).2) (supportedInBidegrees_mono p ρ (hκ s) (by rintro _ rfl; rfl)) hf hk) fun h =>
      CompatibilityTheory.MvPolynomial.mem_support_iff.1 hs (by
        rw [← hco s Φ (fun u => f (u * y) - f u) h2]
        exact congrFun h y)
  have h4 : (k : ℂ_[p]) = ((n + (exponentBidegree w s).2 : ℕ) : ℂ_[p]) := by push_cast; linear_combination h3
  have := Nat.cast_injective h4
  omega

end

end AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
