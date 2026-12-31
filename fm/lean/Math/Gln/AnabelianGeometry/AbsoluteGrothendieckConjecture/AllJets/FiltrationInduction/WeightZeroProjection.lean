import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.KernelSemisimplicity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiltrationInduction.WeightSeparation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem quotientBidegreeFunctionals_mono_bound {i j a b : ℕ} (h : i ≤ j) (h' : a ≤ b ∨ i ≤ b) : QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow i a) ⊆ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) :=
  quotientBidegreeFunctionals_mono p ρ V fun d hd => ⟨by have := hd.1; omega, by have := hd.1; have := hd.2; omega⟩

def functionalsOfOrderLt (hT : TlA p ρ T V) : ℕ →o Submodule ℂ_[p] (F → ℂ_[p]) where
  toFun j := (hT.sub j j).choose
  monotone' i j h := by
    show ((hT.sub i i).choose : Set (F → ℂ_[p])) ⊆ (hT.sub j j).choose
    rw [(hT.sub i i).choose_spec.2, (hT.sub j j).choose_spec.2]
    exact quotientBidegreeFunctionals_mono_bound h (Or.inl h)

theorem mem_functionalsOfOrderLt (hT : TlA p ρ T V) {j : ℕ} {f : F → ℂ_[p]} : f ∈ functionalsOfOrderLt hT j ↔ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j) := by
  rw [← (hT.sub j j).choose_spec.2]; rfl

open Classical in
theorem weightZeroProjection_stable_and_eq_ite (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) {j n : ℕ} (hn : j ≤ n) {e : F → ℂ_[p]}
    (he : e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j)) : weightZeroProjector (SemisimplePart T) n e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1) ∧ weightZeroProjector (SemisimplePart T) n e = weightZeroProjector (SemisimplePart T) j e ∧
      ∀ μ : ℂ_[p], e ∈ T.maxGenEigenspace μ → weightZeroProjector (SemisimplePart T) n e = if μ = 0 then e else 0 := by
  have key : ∀ e ∈ Submodule.span ℂ_[p] {e : F → ℂ_[p] | e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j) ∧
      ∃ k : ℕ, k ≤ j ∧ k ≤ j ∧ e ∈ T.maxGenEigenspace (k : ℂ_[p])},
      weightZeroProjector (SemisimplePart T) n e ∈ functionalsOfOrderLt hT.toTlA j ⊓ T.maxGenEigenspace 0 ∧ weightZeroProjector (SemisimplePart T) n e = weightZeroProjector (SemisimplePart T) j e := by
    intro e he
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨he, k, hk, -, hk'⟩ := he
      rw [weightZeroProjector_apply_of_nat_weight _ (hS k e hk') hk, weightZeroProjector_apply_of_nat_weight _ (hS k e hk') (hk.trans hn)]
      refine ⟨?_, rfl⟩
      split_ifs with h0
      · subst h0; exact ⟨(mem_functionalsOfOrderLt _).2 he, by simpa using hk'⟩
      · exact Submodule.zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ← ha.2, ← hb.2]; exact ⟨Submodule.add_mem _ ha.1 hb.1, rfl⟩
    | smul c a _ ha => rw [map_smul, map_smul, ← ha.2]; exact ⟨Submodule.smul_mem _ c ha.1, rfl⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := key e (hT.memSpanWeights j j e he)
  refine ⟨hT.low j 0 _ (sk_DG_subset_sk_DJ p j j ((mem_functionalsOfOrderLt _).1 h1)) (by simpa using h2), h3, fun μ hμ => ?_⟩
  have h4 := hS 0 _ h2
  have h5 := weightZeroProjector_apply_eigenvector _ (hS μ e hμ) n
  split_ifs with h0
  · subst h0; simpa using h5
  · rw [h5, map_smul, hS μ e hμ, smul_comm, ← h5, zero_smul] at h4
    exact (smul_eq_zero.1 h4).resolve_left h0

theorem weightZeroProjection_mem_SK_vanishes (hT : DerivativeWeightProps p ρ T V) (hV : IsOpenNormalOverN V) {j : ℕ} {e : F → ℂ_[p]} (he : e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j))
    (h0 : ∀ z ∈ V, e z = 0) (n : ℕ) :
    weightZeroProjector (SemisimplePart T) n e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j) ∧ ∀ z ∈ V, weightZeroProjector (SemisimplePart T) n e z = 0 := by
  induction n with
  | zero => exact ⟨he, h0⟩
  | succ n ih =>
    refine ⟨sub_smul_mem_quotientBidegreeFunctionals p hT.toTlA j j ih.1 (hT.semisimplePartMem j j _ ih.1) _, fun z hz => ?_⟩
    have := (hT.locs j _ (sk_DG_subset_sk_DJ p j j ih.1) V hV.2.1 hV.2.2).1 ih.2 z hz
    simp [weightZeroProjector, ih.2 z hz, this]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
