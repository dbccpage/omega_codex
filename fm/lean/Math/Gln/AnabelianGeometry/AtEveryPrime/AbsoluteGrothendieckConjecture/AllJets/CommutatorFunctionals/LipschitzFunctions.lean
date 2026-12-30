import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.CommutatorFunctionals.LipschitzFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
set_option linter.unusedSectionVars false

theorem exists_norm_hom_le_mul_invPrimePow_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpen (V : Set F)) {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), (v : F) ∈ st_M p V k → ‖φ v‖ ≤ C * invPrimePow p k := by
  obtain ⟨C, h0, h1⟩ := FirstOrderJetsCompleteCurves.InductionSteps.st_small_atEveryPrime p H0 F ρ hC V hV φ h.1 h.2
  refine ⟨C, h0, fun k v hv => ?_⟩
  rw [invPrimePow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg p)]
  exact h1 k v hv.2

theorem hom_mem_boundedLipschitzAlgebra_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpen (V : Set F)) {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) : φ ∈ boundedLipschitzAlgebra p V := by
  obtain ⟨C, h0, h1⟩ := exists_norm_hom_le_mul_invPrimePow_atEveryPrime hC hV h
  refine ⟨C, h0, fun w => ?_, fun k m hm w => ?_⟩
  · simpa [invPrimePow] using h1 0 w ⟨w.2, fun l _ _ => by simp⟩
  · rw [h.1.2, add_sub_cancel_right]; exact h1 k m hm

theorem exists_norm_monomial_le_on_level_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpen (V : Set F)) {d : ℕ × ℕ} {m : V → ℂ_[p]} (h : m ∈ Mon p ρ V d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), (v : F) ∈ st_M p V k → ‖m v‖ ≤ C * invPrimePow p k ^ (d.1 + d.2) := by
  have key : ∀ l : List (V → ℂ_[p]), (∀ φ ∈ l, φ ∈ HomsKillingCusps p V) → ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      (v : F) ∈ st_M p V k → ‖l.prod v‖ ≤ C * invPrimePow p k ^ l.length := by
    intro l hl
    induction l with
    | nil => exact ⟨1, zero_le_one, fun k v _ => by simp⟩
    | cons φ l ih =>
      obtain ⟨C, h0, h1⟩ := exists_norm_hom_le_mul_invPrimePow_atEveryPrime hC hV (hl φ (by simp))
      obtain ⟨C2, g0, g1⟩ := ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
      refine ⟨C * C2, mul_nonneg h0 g0, fun k v hv => ?_⟩
      rw [List.prod_cons, Pi.mul_apply, norm_mul, List.length_cons]
      exact (mul_le_mul (h1 k v hv) (g1 k v hv) (norm_nonneg _) (mul_nonneg h0 (invPrimePow_nonneg k))).trans_eq (by ring)
  obtain ⟨l0, l1, e0, e1, h0, h1, rfl⟩ := h
  have := key (l0 ++ l1) fun φ hφ => (List.mem_append.1 hφ).elim (fun a => mem_hm_of_mem_hw p ρ (h0 φ a)) fun a => mem_hm_of_mem_hw p ρ (h1 φ a)
  rwa [List.prod_append, List.length_append, e0, e1] at this

end

end AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
