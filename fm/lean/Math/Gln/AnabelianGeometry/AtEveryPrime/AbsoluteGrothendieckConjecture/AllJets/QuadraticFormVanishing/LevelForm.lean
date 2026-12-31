import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.LevelForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.ConjugationBounds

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

theorem norm_108_mul_quadraticForm_le_atEveryPrime (hp : 2 ≤ p) (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (hG : Gen p ρ V g α β) (hg : 2 ≤ g)
    (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (hκ : SupportedInBidegrees p ρ V {d | d.1 + d.2 = 2} κ)
    (hO : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 4 1), ∀ z ∈ AbelianisationKernel p V, PP (T - DifferenceContractionEnd l) 2 f z = DifferenceContractionEnd κ f z) {A : ℝ}
    (hA1 : 1 ≤ A) (hN : ∀ f ∈ Pol p V 5, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ A * C)
    {ψ : F → ℂ_[p]} (hψ : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0) {C : ℝ} (hC : ∀ v ∈ V, ‖ψ v‖ ≤ C) :
    ‖108 * κ (ψ ^ 2)‖ ≤ A ^ 6 * C ^ 2 := by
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
  have := norm_108_mul_le_pow_six_atEveryPrime hV hA h (kl_eq hV hA h hl hκ hO) hA1 hN (hb2 fun w hw => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hb w hw) (norm_nonneg _)) (commutator_mem_abelianisationKernel p (V.pow_mem hu 1) (V.pow_mem hv 1)) (by
      rw [e, Pi.smul_apply, smul_eq_mul, ← ha, inv_mul_cancel₀ h0]
      simp)
  have e2 : 108 * κ (ψ ^ 2) = 108 * κ ((a⁻¹ • ψ) ^ 2) * a ^ 2 := by
    rw [smul_pow, map_smul, smul_eq_mul]
    field_simp
  rw [e2, norm_mul, norm_pow]
  exact mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (hC _ (surface_generator_mem t)) 2) (by positivity) (by positivity)

end

end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
