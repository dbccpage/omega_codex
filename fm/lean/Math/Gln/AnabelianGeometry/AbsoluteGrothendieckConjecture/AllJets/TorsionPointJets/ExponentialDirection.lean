import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.VanishingOrder.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionInvariance.PolynomialAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Conjugation.BidegreeInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ExponentialTwist

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder MvPowerSeries
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData BidegreeSpan Ctx)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem exp_sub_partial_sum_mem_highOrder (k : ℕ) {g : padicComplexPowerSeries p h} (hg : constantCoeff g = 0) :
    formalSeriesExp g - ∑ d ∈ Finset.range (k + 2), ((d.factorial : ℂ_[p])⁻¹) • g ^ d ∈ as_O p h k := by
  intro I hI
  rw [map_sub, formalSeriesExp, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg),
    finsum_eq_sum_of_support_subset (s := Finset.range (k + 2)), map_sum, sub_eq_zero]
  · exact Finset.sum_congr rfl fun d _ => by simp [PowerSeries.coeff_exp]
  · intro d hd
    by_contra hn
    have h1 : k + 2 ≤ d := by simpa using hn
    have h2 : Finsupp.degree I < d := lt_of_le_of_lt (show Finsupp.degree I ≤ k from hI) (by omega)
    exact hd (by
      show _ • coeff I (g ^ d) = 0
      rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h2) (le_order_pow_of_constantCoeff_eq_zero d hg)),
        smul_zero])

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {W : Subgroup F}

theorem hom_mul_mem_total_degree_succ (hC : Ctx p ρ) (hW : IsOpenNormalOverN W) {φ g : W → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p W) {d : ℕ}
    (hg : g ∈ BidegreeSpan p ρ W {q | q.1 + q.2 = d}) : φ * g ∈ BidegreeSpan p ρ W {q | q.1 + q.2 = d + 1} := by
  obtain ⟨φ0, h0, φ1, h1, rfl⟩ := InnerNilpotentPart.DerivativeBasics.exists_weight_decomp_of_mem_homsKillingCusps hC hW.1 hW.2.1 hφ
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨a, b⟩, hd, hg⟩ := hg
    have h2 : g ∈ BidegreeSpan p ρ W {(a, b)} := Submodule.subset_span ⟨_, rfl, hg⟩
    have hd' : a + b = d := hd
    rw [add_mul]
    exact add_mem (ConjugationDerivative.bidegree_polynomials_mono (by rintro _ rfl; show a + 1 + b = d + 1; omega) (ConjugationDerivative.weightZero_mul_mem_bidegree_succ_left h0 h2))
      (ConjugationDerivative.bidegree_polynomials_mono (by rintro _ rfl; show a + (b + 1) = d + 1; omega) (ConjugationDerivative.weightOne_mul_mem_bidegree_succ_right h1 h2))
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem functional_mul_log_combination (ψ : padicComplexPowerSeries p h →ₗ[ℂ_[p]] ℂ_[p]) (f : padicComplexPowerSeries p h) (b : Fin h → ℂ_[p]) :
    ψ (f * lg p b) = ∑ i, b i * ψ (f * logOneAddX₂ p i) := by
  rw [lg, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem functional_log_pow_mem_total_degree (hC : Ctx p ρ) (hW : IsOpenNormalOverN W) (a : Fin h → F → ℂ_[p]) (ha : ∀ i, (fun v : W => a i v) ∈ HomsKillingCusps p W) (d : ℕ) :
    ∀ ψ : padicComplexPowerSeries p h →ₗ[ℂ_[p]] ℂ_[p], (fun v : W => ψ (lg p (fun i => a i v) ^ d)) ∈ BidegreeSpan p ρ W {q | q.1 + q.2 = d} := by
  induction d with
  | zero =>
    intro ψ
    have h1 : (1 : W → ℂ_[p]) ∈ BidegreeSpan p ρ W {q | q.1 + q.2 = 0} :=
      Submodule.subset_span ⟨(0, 0), rfl, [], [], rfl, rfl, by simp, by simp, by simp⟩
    have e : (fun v : W => ψ (lg p (fun i => a i v) ^ 0)) = ψ 1 • (1 : W → ℂ_[p]) := by funext v; simp
    rw [e]
    exact Submodule.smul_mem _ _ h1
  | succ d ih =>
    intro ψ
    have e : (fun v : W => ψ (lg p (fun i => a i v) ^ (d + 1))) = ∑ i, (fun v : W => a i v) *
        fun v : W => (ψ ∘ₗ LinearMap.mulRight ℂ_[p] (logOneAddX₂ p i)) (lg p (fun i => a i v) ^ d) := by
      funext v
      rw [pow_succ, functional_mul_log_combination, Finset.sum_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun i _ => hom_mul_mem_total_degree_succ hC hW (ha i) (ih _)

theorem direction_exp_eq_functional_log (hC : Ctx p ρ) (hW : IsOpenNormalOverN W) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : SupportedInBidegrees p ρ W {(1, 0)} l)
    (a : Fin h → F → ℂ_[p]) (ha : ∀ i, (fun v : W => a i v) ∈ HomsKillingCusps p W) (k : ℕ) (ψ : padicComplexPowerSeries p h →ₗ[ℂ_[p]] ℂ_[p])
    (hψ : ∀ g ∈ as_O p h k, ψ g = 0) (m : F → ℂ_[p]) (hm : ∀ w ∈ W, m w = ψ (formalSeriesExp (lg p fun i => a i w))) :
    l m = ψ (lg p fun i => l (a i)) := by
  have e1 : l m = l (∑ d ∈ Finset.range (k + 2), ((d.factorial : ℂ_[p])⁻¹) •
      fun w : F => ψ (lg p (fun i => a i w) ^ d)) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hl.1 _ fun w hw => ?_
    have h1 := hψ _ (exp_sub_partial_sum_mem_highOrder k (Sec.constantCoeff_logForm fun i => a i w))
    rw [map_sub, map_sum] at h1
    rw [Pi.sub_apply, hm w hw, Finset.sum_apply]
    simpa using h1
  rw [e1, map_sum, Finset.sum_eq_single 1]
  · have e2 : (fun w : F => ψ (lg p (fun i => a i w) ^ 1)) = ∑ i, ψ (1 * logOneAddX₂ p i) • a i := by
      funext w
      rw [pow_one, ← one_mul (lg p _), functional_mul_log_combination, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e2, ← one_mul (lg p _), functional_mul_log_combination]
    simp [mul_comm]
  · intro d _ hd
    rw [map_smul, DirectionInvariance.form_eq_zero_of_supportedInBidegrees_disjoint hl (D := {q | q.1 + q.2 = d}) (by
      rintro q hq rfl
      exact hd (Eq.symm hq)) (functional_log_pow_mem_total_degree hC hW a ha d ψ), smul_zero]
  · simp
end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
