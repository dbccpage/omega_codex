import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.KernelSemisimplicity

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
open AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)

theorem le_of_forall_maxGenEigenspace_mem {K N : Type} [Field K] [IsAlgClosed K] [AddCommGroup N] [Module K N] (A : Module.End K N)
    (S Z : Submodule K N) [FiniteDimensional K S] (hS : ∀ f ∈ S, A f ∈ S)
    (hZ : ∀ (k : K) (e : N), e ∈ S → e ∈ A.maxGenEigenspace k → e ∈ Z) : S ≤ Z := by
  have h : (⊤ : Submodule K S) ≤ Z.comap S.subtype := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top (A.restrict hS)]
    refine iSup_le fun k e he => hZ k e e.2 ?_
    rw [Module.End.mem_maxGenEigenspace] at he ⊢
    obtain ⟨m, hm⟩ := he
    refine ⟨m, ?_⟩
    have key : ∀ (m : ℕ) (e : S), ((((A.restrict hS : Module.End K S) - k • 1) ^ m) e : S) =
        ((A - k • 1) ^ m) (e : N) := by
      intro m
      induction m with
      | zero => intro e; simp
      | succ m ih => intro e; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; simp
    rw [← key, hm]; rfl
  exact fun f hf => h (x := ⟨f, hf⟩) trivial

theorem eq_zero_of_mem_maxGenEigenspace_of_ne {K N : Type} [Field K] [AddCommGroup N] [Module K N] (A : Module.End K N) {k k' : K} (h : k ≠ k')
    {e : N} (h1 : e ∈ A.maxGenEigenspace k) (h2 : e ∈ A.maxGenEigenspace k') : e = 0 :=
  Submodule.disjoint_def.1 ((Module.End.independent_maxGenEigenspace A).pairwiseDisjoint h) e h1 h2

theorem auxiliary_zero_case {D : Set (ℕ × ℕ)} (hD : ∀ d : ℕ × ℕ, d ∉ D) {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V D) : f = 0 :=
  quotientBidegreeFunctionals_degree_zero_eq_zero p 0 (quotientBidegreeFunctionals_mono p ρ V (fun d hd => (hD d hd).elim) hf)

theorem functional_degree_one_mul_eq_add {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow 1)) (v : V) (y : F) : f (v * y) = f v + f y := by
  have h := difference_mem_bidegreeSpan_lt p ρ V _ (hf.1.2.2 y) v
  have hE : {h : V → ℂ_[p] | ∃ d ∈ {d' : ℕ × ℕ | ∃ d ∈ TotalDegreeBelow 1, d' < d}, h ∈ Mon p ρ V d} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨d', ⟨d, hd, hlt⟩, -⟩
    have := Prod.lt_iff.1 hlt
    have h1 : d.1 + d.2 < 1 := hd
    omega
  rw [BidegreeSpan, hE, Submodule.span_empty] at h
  have h0 := congrFun ((Submodule.mem_bot ℂ_[p]).mp h) 1
  simp only [dy, one_mul, OneMemClass.coe_one, hf.1.2.1, Pi.zero_apply] at h0
  linear_combination h0

theorem restrict_mem_Hm_of_mem_SK {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow 1)) : (fun v : V => f v) ∈ HomsKillingCusps p V :=
  ⟨⟨hf.1.1.comp continuous_subtype_val, fun u v => functional_degree_one_mul_eq_add hf u v⟩, fun r hr => by
    have := hf.2 1 r hr
    rwa [one_mul, hf.1.2.1] at this⟩

variable (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F)) (hA : TlA p ρ T V)
include hC hT hV hVo hA

theorem derivative_sq_sub_derivative_eq_zero {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1)) (v : V) : T (T f) v - T f v = 0 := by
  obtain ⟨φ0, h0, φ1, h1, e⟩ := exists_weight_decomp_of_mem_homsKillingCusps hC hV hVo (restrict_mem_Hm_of_mem_SK (dg_self_eq_dj 1 ▸ hf))
  have e1 := derivative_eq_weightOne_part hC hT hV hVo h0 h1 (finiteFunction_of_mem_polynomial hC hT hV hVo (hA.st 1 1 f hf).2.1) fun v => congrFun e v
  rw [derivative_eq_weight_mul hC hT hV hVo h1 (finiteFunction_of_mem_polynomial hC hT hV hVo (hA.st 1 1 _ (hA.st 1 1 f hf).1).2.1) e1, e1]
  simp

theorem eq_zero_of_eigenvalue_ne_zero_ne_one {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1)) {k : ℂ_[p]} (hk : f ∈ T.maxGenEigenspace k)
    (h0 : k ≠ 0) (h1 : k ≠ 1) : f = 0 := by
  have hg := sub_smul_mem_quotientBidegreeFunctionals p hA 1 1 (hA.st 1 1 _ (hA.st 1 1 f hf).1).1 (hA.st 1 1 f hf).1 1
  rw [one_smul] at hg
  have hz : T (T (T f) - T f) = 0 := killsQuotientFunctions_holds p H0 F ρ hC T hT V hV hVo _ fun v hv y => by
    rw [dg_self_eq_dj] at hg
    rw [functional_degree_one_mul_eq_add hg ⟨v, hv⟩ y, Pi.sub_apply, derivative_sq_sub_derivative_eq_zero hC hT hV hVo hA hf, zero_add]
  have hTk : T f ∈ T.maxGenEigenspace k := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) k hk
  have h2 : T f - f = 0 := eq_zero_of_mem_maxGenEigenspace_of_ne T h0 (sub_mem hTk hk)
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simpa [pow_two] using hz⟩)
  exact eq_zero_of_mem_maxGenEigenspace_of_ne T h1 hk ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using h2⟩)

omit hC hT hV hVo in
theorem leftAction_mem_maxGenEigenspace_sub {j b a : ℕ} {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : SupportedInBidegrees p ρ V {d | d.2 = a} κ) {f : F → ℂ_[p]}
    (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) {k : ℂ_[p]} (hk : f ∈ T.maxGenEigenspace k) :
    DifferenceContractionEnd κ f ∈ T.maxGenEigenspace (k - a) :=
  mem_maxGenEigenspace_sub_of_shift p _ (fun f hf c => sub_smul_mem_quotientBidegreeFunctionals p hA j b (hA.st j b f hf).1 hf c) (DifferenceContractionEnd κ) a
    (fun f hf => (hA.functionalCondition j f (sk_DG_subset_sk_DJ p j b hf).1 κ hκ.1).2 a hκ) k hf hk

theorem exists_eigenvalue_eq_natCast_le_bounds (j : ℕ) : ∀ (b : ℕ) (k : ℂ_[p]), ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), f ∈ T.maxGenEigenspace k → f ≠ 0 →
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
    exact (hne (eq_zero_of_eigenvalue_ne_zero_ne_one hC hT hV hVo hA h1 hk k0 k1)).elim

theorem mem_quotientBidegreeFunctionals_succ_of_maxGenEigenspace (j k : ℕ) (f : F → ℂ_[p]) (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j)) (hk : f ∈ T.maxGenEigenspace (k : ℂ_[p])) :
    f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j (k + 1)) := by
  obtain ⟨H, R, x, w, hFr, κ, hκ, hco⟩ := hA.coef
  refine ⟨⟨hf.1.1, hf.1.2.1, fun y => ?_⟩, hf.2⟩
  obtain ⟨Φ, h1, h2⟩ := exists_mvPolynomial_eq_difference p hFr f hf.1 y
  refine (hFr.2.2.2.2.2.2 _ _).2 ⟨Φ, fun s hs => ⟨h1 s hs, ?_⟩, h2⟩
  rw [← dg_self_eq_dj] at hf
  obtain ⟨n, -, -, h3⟩ := exists_eigenvalue_eq_natCast_le_bounds hC hT hV hVo hA _ _ _ _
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
