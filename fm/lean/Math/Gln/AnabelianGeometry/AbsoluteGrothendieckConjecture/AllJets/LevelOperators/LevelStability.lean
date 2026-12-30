import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.LevelFunctionals

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {k : ℕ} {D : Set (ℕ × ℕ)}
set_option linter.unusedSectionVars false

theorem exists_leftAction_eq_sum_translate (hC : Ctx p ρ) (hM : IsOpenNormalOverN V) (hD : D.Finite) {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) :
    ∃ c : V →₀ ℂ_[p], ∀ f ∈ QuotientBidegreeFunctionals p ρ V D, DifferenceContractionEnd κ f = ∑ w ∈ c.support, c w • tr (w : F) f := by
  have := (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hM.1 hM.2.1).1 D hD
  obtain ⟨c, hc⟩ := exists_form_eq_sum_eval hκ (BidegreeSpan p ρ V D)
  refine ⟨c, fun f hf => funext fun y => ?_⟩
  rw [Finset.sum_apply]
  exact hc _ (hf.1.2.2 y)

theorem lf_mem_lev (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) (hD : D.Finite)
    {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup (st_M p V k) κ) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) :
    DifferenceContractionEnd κ f ∈ Lev p ρ V k D := by
  obtain ⟨c, hc⟩ := exists_leftAction_eq_sum_translate hC hM hD hκ
  rw [hc f (mem_quotientBidegreeFunctionals_of_mem_level hC hV hf)]
  exact (levelFunctionalsSubmodule ρ V k D).sum_mem fun w _ => (levelFunctionalsSubmodule ρ V k D).smul_mem _ (translate_mem_level hV hf (st_M_le p V k w.2))

theorem leftAction_eq_zero_of_level_of_disjoint {S : Set (ℕ × ℕ)} {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup (st_M p V k) κ) (hS : SupportedInBidegrees p ρ V S κ)
    (hD : ∀ d ∈ D, d ∉ S) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) : DifferenceContractionEnd κ f = 0 := by
  funext y
  obtain ⟨h, hh, e⟩ := hf.2.2.2 y
  have h1 := hκ ((fun w => f (w * y) - f w) - xt p V 1 h) fun v hv => by
    simp [xt, st_M_le p V k hv, e ⟨v, st_M_le p V k hv⟩ hv]
  rw [map_sub, hg_apply_eq_zero_of_mem_QQ_disjoint p hS hD hh (xt p V 1 h) fun v => by simp [xt], sub_zero] at h1
  exact h1

theorem supportedInBidegrees_of_le (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) {N : Subgroup F} (hN : N ≤ V) {S : Set (ℕ × ℕ)}
    {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : SupportedInBidegrees p ρ N S κ) : SupportedInBidegrees p ρ V S κ :=
  ⟨fun m hm => hκ.1 m fun v hv => hm v (hN hv), fun d hd m hm => hκ.2 d hd m (monomial_restrict_mem_monomials hC hV hN hm)⟩

theorem mem_level_of_forall_leftAction_eq_zero {f : F → ℂ_[p]} (h1 : Continuous f) (h2 : f 1 = 0) (h3 : FactorsThroughCuspQuotient f)
    (h : ∀ κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], Sup (st_M p V k) κ → SupportedInBidegrees p ρ V Dᶜ κ → DifferenceContractionEnd κ f = 0) :
    f ∈ Lev p ρ V k D := by
  refine ⟨h1, h2, h3, fun y => ?_⟩
  let r : (V → ℂ_[p]) →ₗ[ℂ_[p]] (st_M p V k → ℂ_[p]) := LinearMap.funLeft _ _ fun v => ⟨v, st_M_le p V k v.2⟩
  obtain ⟨a, ha, e⟩ := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ((BidegreeSpan p ρ V D).map r)
    (fun v => f (v * y) - f v)).1 fun φ hφ => by
      rw [Submodule.mem_dualAnnihilator] at hφ
      have s : ∀ m : F → ℂ_[p], (∀ v ∈ st_M p V k, m v = 0) → φ (fun v => m v) = 0 := fun m hm => by
        rw [show (fun v : st_M p V k => m v) = 0 from funext fun v => hm v v.2, map_zero]
      exact congrFun (h (φ.comp (LinearMap.funLeft _ _ Subtype.val)) s ⟨fun m hm => s m fun v hv =>
        hm v (st_M_le p V k hv), fun d hd m hm => hφ _ ⟨_, Submodule.subset_span ⟨d, not_not.1 hd, hm⟩, rfl⟩⟩) y
  exact ⟨a, ha, fun v hv => (congrFun e ⟨v, hv⟩).symm⟩

theorem derivative_mem_level₂ (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hT : TlA p ρ T (st_M p V k)) {j b : ℕ} {f : F → ℂ_[p]}
    (hf : f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b)) : T f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b) := by
  classical
  have hs := mem_quotientBidegreeFunctionals_of_mem_level hC hV hf
  have hTs := (hT.st j b f hs).1
  refine mem_level_of_forall_leftAction_eq_zero hTs.1.1 hTs.1.2.1 hTs.2 fun κ hκ hκD => ?_
  choose κ' h1 h2 using fun t => exists_form_bidegree_part p hT t κ (S := Set.univ) ⟨hκ, fun d hd => absurd trivial hd⟩
  have h3 : ∀ t (m : F → ℂ_[p]), (fun v : st_M p V k => m v) ∈ Mon p ρ (st_M p V k) t → κ m = κ' t m :=
    fun t m hm => h2 t {t} (fun d hd _ => hd) m (Submodule.subset_span ⟨t, rfl, hm⟩)
  have h4 : ∀ t, DifferenceContractionEnd (κ' t) f = 0 := fun t => leftAction_eq_zero_of_level_of_disjoint (S := (TotalAndWeightOneDegreeBelow j b)ᶜ) (h1 t).1
    ⟨fun m hm => (h1 t).1 m fun v hv => hm v (st_M_le p V k hv), fun d hd m hm => by
      have hm' := monomial_restrict_mem_monomials hC hV (st_M_le p V k) hm
      by_cases e : d = t
      · rw [← h3 t m (e ▸ hm'), hκD.2 d hd m hm]
      · exact (h1 t).2 d e m hm'⟩ (fun d hd => not_not.2 hd) hf
  have h5 : ∀ t, DifferenceContractionEnd (κ' t) (T f) = 0 := fun t => by
    rw [(hT.functionalCondition j f (sk_DG_subset_sk_DJ p j b hs).1 _ (h1 t).1).2 t.2 (supportedInBidegrees_mono p ρ (h1 t) (by rintro _ rfl; rfl)), h4, map_zero,
      smul_zero, add_zero]
  have h6 : SupportedInBidegrees p ρ (st_M p V k) (TotalAndWeightOneDegreeBelow j b)ᶜ (κ - ∑ t ∈ (finite_boundedBidegrees j b).toFinset, κ' t) := by
    refine ⟨fun m hm => ?_, fun d hd m hm => ?_⟩
    · rw [LinearMap.sub_apply, LinearMap.sum_apply, hκ m hm, Finset.sum_eq_zero fun t _ => (h1 t).1 m hm, sub_zero]
    · rw [LinearMap.sub_apply, LinearMap.sum_apply, h3 d m hm, Finset.sum_eq_single d
        (fun t _ ht => (h1 t).2 d (fun e => ht (Eq.symm e)) m hm)
        (fun h => absurd ((finite_boundedBidegrees j b).mem_toFinset.2 (not_not.1 hd)) h), sub_self]
  funext y
  have h7 := hg_apply_eq_zero_of_mem_QQ_disjoint p h6 (fun d hd => not_not.2 hd) (hTs.1.2.2 y) (fun w => T f (w * y) - T f w) fun _ => rfl
  have h8 : ∀ t, κ' t (fun w => T f (w * y) - T f w) = 0 := fun t => congrFun (h5 t) y
  rw [LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_eq_zero fun t _ => h8 t, sub_zero] at h7
  exact h7

theorem mem_level_one_of_mem_level_two (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) {j : ℕ} {f : F → ℂ_[p]}
    (hf : f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j 2)) (h1 : f ∈ QuotientBidegreeFunctionals p ρ (st_M p V k) (TotalAndWeightOneDegreeBelow j 1)) : f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j 1) := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun y => ?_⟩
  obtain ⟨h, hh, e⟩ := hf.2.2.2 y
  have hle : BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j 2) ≤ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j 1) ⊔ BidegreeSpan p ρ V {d | d.2 = 1} := Submodule.span_le.2 (by
    rintro m ⟨d, hd, hm⟩
    by_cases h0 : d.2 = 1
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨d, h0, hm⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨d, ⟨hd.1, by have := hd.2; omega⟩, hm⟩))
  obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 (hle hh)
  have h2 : (fun v : st_M p V k => a' ⟨v, st_M_le p V k v.2⟩) ∈
      BidegreeSpan p ρ (st_M p V k) (TotalAndWeightOneDegreeBelow j 1) ⊓ BidegreeSpan p ρ (st_M p V k) {d | d.2 = 1} := by
    refine ⟨?_, monomialSpan_restrict_mem hC hV _ ha'⟩
    refine (congrArg (· ∈ BidegreeSpan p ρ (st_M p V k) (TotalAndWeightOneDegreeBelow j 1)) (funext fun v => ?_)).mpr
      (Submodule.sub_mem _ (h1.1.2.2 y) (monomialSpan_restrict_mem hC hV (st_M_le p V k) ha))
    have := e ⟨v, st_M_le p V k v.2⟩ v.2
    simp only [Pi.add_apply, Pi.sub_apply, dy] at this ⊢
    linear_combination -this
  have h3 : {h : st_M p V k → ℂ_[p] | ∃ d ∈ TotalAndWeightOneDegreeBelow j 1 ∩ {d | d.2 = 1}, h ∈ Mon p ρ (st_M p V k) d} = ∅ :=
    Set.eq_empty_of_forall_notMem (by
      rintro _ ⟨d, ⟨⟨-, h1⟩, h2⟩, -⟩
      have : d.2 = 1 := h2
      omega)
  rw [(FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC _ hM.1 hM.2.1).2.2.1, BidegreeSpan, h3, Submodule.span_empty, Submodule.mem_bot] at h2
  refine ⟨a, ha, fun v hv => ?_⟩
  rw [e v hv, Pi.add_apply, show a' v = 0 from congrFun h2 ⟨v, hv⟩, add_zero]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
