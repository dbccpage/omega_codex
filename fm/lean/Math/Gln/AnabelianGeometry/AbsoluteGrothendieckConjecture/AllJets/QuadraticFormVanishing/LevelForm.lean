import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.ConjugationBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.CycleUniqueness

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {l κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {g : ℕ} {α β : Fin g → V}

theorem kl_two (hp : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have h2 : ‖(2 : ℂ_[p])‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one ℂ_[p] 2
  refine le_antisymm h2 (not_lt.1 fun h => ?_)
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
    rw [InnerNilpotentPart.TransferCorestriction.norm_prime_padicComplex₄]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have e : (1 : ℂ_[p]) = p + ((-m : ℤ) : ℂ_[p]) * 2 := by
    have := congrArg (Nat.cast : ℕ → ℂ_[p]) hm
    push_cast at this ⊢
    linear_combination -this
  have := padicComplex_norm_add_le (le_max_left ‖(p : ℂ_[p])‖ ‖(2 : ℂ_[p])‖) (padicComplex_norm_intCast_mul_le (-m) (le_max_right _ _))
  rw [← e, norm_one] at this
  exact absurd this (not_le.2 (max_lt hp1 h))

theorem kl_quad (hp : p ≠ 2) (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (hG : Gen p ρ V g α β) (hg : 2 ≤ g)
    (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (hκ : SupportedInBidegrees p ρ V {d | d.1 + d.2 = 2} κ)
    (hO : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 4 1), ∀ z ∈ AbelianisationKernel p V, PP (T - DifferenceContractionEnd l) 2 f z = DifferenceContractionEnd κ f z) {A : ℝ}
    (hA1 : 1 ≤ A) (hN : ∀ f ∈ Pol p V 5, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ A * C)
    {ψ : F → ℂ_[p]} (hψ : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0) {C : ℝ} (hC : ∀ v ∈ V, ‖ψ v‖ ≤ C) :
    ‖54 * κ (ψ ^ 2)‖ ≤ A ^ 6 * C ^ 2 := by
  have : Nonempty (Fin g × Bool) := ⟨(⟨0, by omega⟩, true)⟩
  obtain ⟨t, ht⟩ := Finite.exists_max fun t => ‖ψ (gn α β t)‖
  have hb : ∀ v ∈ V, ‖ψ v‖ ≤ ‖ψ (gn α β t)‖ := fun v hv =>
    hG.surface₃.bd _ (mem_hom_of_mem_weightSpace hψ) _ (norm_nonneg _) (fun i => ⟨ht (i, false), ht (i, true)⟩) ⟨v, hv⟩
  by_cases h0 : ψ (gn α β t) = 0
  · rw [hκ.1 (ψ ^ 2) fun v hv => by simp [norm_le_zero_iff.1 (by simpa [h0] using hb v hv : ‖ψ v‖ ≤ 0)]]
    simp only [mul_zero, norm_zero]
    positivity
  set a := ψ (gn α β t) with ha
  have hψ' : (fun v : V => (a⁻¹ • ψ) v) ∈ WeightHomSpan p ρ V 0 := Submodule.smul_mem _ a⁻¹ hψ
  obtain ⟨Φ, h, ⟨u, hu, v, hv, e⟩, hb2⟩ := exists_family_norm_commutator_eq hV hG hg hψ' t
  have := kl_bd hV hA h (kl_eq hV hA h hl hκ hO) hA1 hN (hb2 fun w hw => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hb w hw) (norm_nonneg _)) (commutator_mem_abelianisationKernel p (V.pow_mem hu 1) (V.pow_mem hv 1)) (by
      rw [e, kl_two hp, Pi.smul_apply, smul_eq_mul, ← ha, inv_mul_cancel₀ h0]
      simp)
  have e2 : 54 * κ (ψ ^ 2) = 54 * κ ((a⁻¹ • ψ) ^ 2) * a ^ 2 := by
    rw [smul_pow, map_smul, smul_eq_mul]
    field_simp
  rw [e2, norm_mul, norm_pow]
  exact mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (hC _ (surface_generator_mem t)) 2) (by positivity) (by positivity)

theorem quadraticVanishing_conjInvariant [CompactSpace F] (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (hG : Gen p ρ V g α β) (hg : 2 ≤ g)
    (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (hκ : SupportedInBidegrees p ρ V {d | d.1 + d.2 = 2} κ)
    (hO : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 4 1), ∀ z ∈ AbelianisationKernel p V, PP (T - DifferenceContractionEnd l) 2 f z = DifferenceContractionEnd κ f z)
    (hQ : ∀ D D', BidegreeSpan p ρ V D ⊓ BidegreeSpan p ρ V D' = BidegreeSpan p ρ V (D ∩ D')) (q : F)
    (hw : ∀ φ ∈ WeightHomSpan p ρ V 0, cj p hV.1 q⁻¹ φ ∈ WeightHomSpan p ρ V 0) {a : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (ha : SupportedInBidegrees p ρ V {(1, 0), (0, 1)} a)
    (hc : ∀ j b : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), (fun y : F => f (q * y * q⁻¹)) ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ∧
      ∀ V0 : Subgroup F, IsOpenNormalOverN V0 → (∀ z ∈ AbelianisationKernel p V0, z ∈ V ∧ ∀ y : F, f (z * y) = f z + f y) →
        ∀ z ∈ AbelianisationKernel p V0, T f (q * z * q⁻¹) = T (fun y : F => f (q * y * q⁻¹)) z + DifferenceContractionEnd a f (q * z * q⁻¹))
    {ψ : F → ℂ_[p]} (hψ : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0) :
    κ ((fun y => ψ (q * y * q⁻¹)) ^ 2) = κ (ψ ^ 2) := by
  by_cases h0 : (fun v : V => ψ v) = 0
  · have z : ∀ v ∈ V, ψ v = 0 := fun v hv => congrFun h0 ⟨v, hv⟩
    exact kl_sup hκ.1 fun v hv => by simp [z v hv, z _ (hV.1.conj_mem v hv q)]
  obtain ⟨Φ, h, hz⟩ := kl_nz hV hG hg hψ h0
  obtain ⟨z, hz, hne⟩ := hz V hV
  have h' := functional_family_conj hV.1 h q (by
    convert hw _ hψ using 2
    simp [cj]) fun n => (hc n 1 _ (h.sk n)).1
  obtain ⟨a', ha', he⟩ := kl_proj hQ ha
  have e := kernel_equation_conj hV hA h q h' ha' (fun f hf => ⟨(hc 4 1 f hf).1, by
    rw [← he f hf]
    exact (hc 4 1 f hf).2 V hV fun z hz => ⟨hz.1, map_mul_of_mem_abelianisationKernel p ρ hf.1 hz⟩⟩) (kl_eq hV hA h hl hκ hO)
  refine kl_uniq hV hA h' (kl_eq hV hA h' hl hκ hO) e (z := q⁻¹ * z * q)
    ⟨by simpa using hV.1.conj_mem z hz.1 q⁻¹, fun φ hφ => hz.2 _ (InnerNilpotentPart.TransferCorestriction.cj_mem_hm_of_normal hV.1 q hφ)⟩ ?_
  simpa [mul_assoc] using hne

theorem exists_weightZero_bounded_trace_eq (hV : V.Normal) (hB : Bas p ρ T V) {n : ℕ} (t : Fin n → F)
    (hc : ∀ (q : F) (k : ℤ), ∀ φ ∈ WeightHomSpan p ρ V k, cj p hV q φ ∈ WeightHomSpan p ρ V k) {A : ℝ} (hA1 : 1 ≤ A)
    (hN : ∀ f ∈ Pol p V 5, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ A * C)
    {φ b : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0) (hb : b ∈ HomsKillingCusps p V) {C : ℝ} (hC : ∀ v, ‖b v‖ ≤ C)
    (e : ∀ v, ∑ i, cj p hV (t i) b v = φ v) :
    ∃ b0 ∈ WeightHomSpan p ρ V 0, (∀ v, ‖b0 v‖ ≤ A * C) ∧ ∀ v, ∑ i, cj p hV (t i) b0 v = φ v := by
  obtain ⟨b0, h0, b1, h1, rfl⟩ := hB.dec b hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  refine ⟨b0, h0, fun v => ?_, fun v => ?_⟩
  · have a1 : ‖b1 v‖ ≤ A * C := by
      rw [← InnerNilpotentPart.AdjointOperator.ad_Thom hB (InnerNilpotentPart.AdjointOperator.extendByZero_mem_quotientPolynomialFunctions hB hb) h0 h1 (fun u => InnerNilpotentPart.AdjointOperator.extendByZero_coe_apply _ u) v]
      refine hN _ (hB.mono 4 (hB.mono 3 (InnerNilpotentPart.AdjointOperator.extendByZero_mem_quotientPolynomialFunctions hB hb).1)) C (fun y => ?_) v
      unfold xt
      split_ifs
      · exact hC _
      · simpa using hC0
    have := padicComplex_norm_add_le ((hC v).trans (le_mul_of_one_le_left hC0 hA1)) (padicComplex_norm_intCast_mul_le (-1) a1)
    simpa using this
  · have hm := InnerNilpotentPart.AdjointOperator.extendByZero_mem_quotientPolynomialFunctions hB ((hB.sub 0).2 _ hφ)
    have e1 := InnerNilpotentPart.AdjointOperator.ad_Thom hB hm hφ (Submodule.zero_mem _) (fun u => by simp [InnerNilpotentPart.AdjointOperator.extendByZero_coe_apply]) v
    have e3 : ∀ u, φ u = (∑ i, cj p hV (t i) b0) u + (∑ i, cj p hV (t i) b1) u := fun u => by
      rw [← e u]
      simp only [Finset.sum_apply, ← Finset.sum_add_distrib]
      rfl
    have e2 := InnerNilpotentPart.AdjointOperator.ad_Thom hB hm (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => hc (t i) 0 _ h0)
      (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => hc (t i) 1 _ h1) (fun u => by
        rw [InnerNilpotentPart.AdjointOperator.extendByZero_coe_apply, e3 u]) v
    rw [e3 v, ← e2, e1, Finset.sum_apply]
    simp
end
end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
