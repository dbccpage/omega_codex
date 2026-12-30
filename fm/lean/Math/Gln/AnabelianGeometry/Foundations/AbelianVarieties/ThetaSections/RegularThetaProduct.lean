import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part02

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def WeightedSingleSum {α ι : Type} [Fintype ι] (V : ι → α) (s : ι → ℤ) : α →₀ ℤ :=
  ∑ k, Finsupp.single (V k) (s k)

theorem weightedSingleSum_apply {α ι : Type} [Fintype ι] (V : ι → α) (s : ι → ℤ) (a : α) :
    WeightedSingleSum V s a = ∑ k, if V k = a then s k else 0 := by
  unfold WeightedSingleSum
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem weightedSingleSum_apply_self {α ι : Type} [Fintype ι] {V : ι → α} (hV : Function.Injective V)
    (s : ι → ℤ) (k : ι) : WeightedSingleSum V s (V k) = s k := by
  rw [weightedSingleSum_apply]
  simp only [hV.eq_iff]
  simp

theorem support_weightedSingleSum {α ι : Type} [DecidableEq α] [Fintype ι] {V : ι → α} (hV : Function.Injective V)
    {s : ι → ℤ} (hs : ∀ k, s k ≠ 0) :
    (WeightedSingleSum V s).support = Finset.univ.image V := by
  ext a
  rw [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro ha
    by_contra hn
    push Not at hn
    apply ha
    rw [weightedSingleSum_apply]
    exact Finset.sum_eq_zero fun k _ => by simp [hn k (Finset.mem_univ _)]
  · rintro ⟨k, _, rfl⟩
    rw [weightedSingleSum_apply_self hV]
    exact hs k

theorem prod_weightedSingleSum {α ι β : Type} [DecidableEq α] [Fintype ι] [CommMonoid β] {V : ι → α}
    (hV : Function.Injective V) {s : ι → ℤ} (hs : ∀ k, s k ≠ 0) (φ : α → ℤ → β) :
    (WeightedSingleSum V s).prod φ = ∏ k, φ (V k) (s k) := by
  unfold Finsupp.prod
  rw [support_weightedSingleSum hV hs, Finset.prod_image (fun x _ y _ h => hV h)]
  exact Finset.prod_congr rfl fun k _ => by rw [weightedSingleSum_apply_self hV]

theorem sum_weightedSingleSum {α ι β : Type} [DecidableEq α] [Fintype ι] [AddCommMonoid β] {V : ι → α}
    (hV : Function.Injective V) {s : ι → ℤ} (hs : ∀ k, s k ≠ 0) (φ : α → ℤ → β) :
    (WeightedSingleSum V s).sum φ = ∑ k, φ (V k) (s k) := by
  unfold Finsupp.sum
  rw [support_weightedSingleSum hV hs, Finset.sum_image (fun x _ y _ h => hV h)]
  exact Finset.sum_congr rfl fun k _ => by rw [weightedSingleSum_apply_self hV]

theorem prod_support_neg_weightedSingleSum {α ι β : Type} [DecidableEq α] [Fintype ι] [CommMonoid β] {V : ι → α}
    (hV : Function.Injective V) {s : ι → ℤ} (hs : ∀ k, s k ≠ 0) (ψ : α → β) :
    (∏ v ∈ (WeightedSingleSum V s).support with WeightedSingleSum V s v < 0, ψ v) =
      ∏ k, if s k < 0 then ψ (V k) else 1 := by
  rw [Finset.prod_filter, support_weightedSingleSum hV hs, Finset.prod_image (fun x _ y _ h => hV h)]
  exact Finset.prod_congr rfl fun k _ => by rw [weightedSingleSum_apply_self hV]

theorem regular_theta_zpow_prod (hN : ThetaFunctionFirstStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) {r : ℕ} (B : Fin r → T.M) (hB : ∀ j, T.IsFixedOverSubfield L (B j)) {ι : Type} [Fintype ι]
    (V : ι → (Fin (r + 1) → ℤ)) (hV : Function.Injective V) (s : ι → ℤ) (hs : ∀ i, s i ≠ 0)
    (hp0 : ∀ i, ¬ (p : ℤ) ∣ V i 0) (h1 : ∑ i, s i * V i 0 = 0) (h2 : ∑ i, s i * V i 0 ^ 2 = 0)
    (h3 : ∀ j : Fin r, ∑ i, s i * (V i 0 * V i j.succ) = 0) :
    T.IsRationalPeriodicFunction L (fun X => ∏ i, if s i < 0 then T.ϑ (T.intLinearCombination (V i) (Fin.cons X B)) else 1)
      (fun X => ∏ i, T.ϑ (T.intLinearCombination (V i) (Fin.cons X B)) ^ s i) := by
  have H := hN p K k Ω hp hU h T hT L hL r B (WeightedSingleSum V s) hB ?_ ?_ ?_ ?_
  · refine ThetaVarietyData.isRationalPeriodicFunction_congr T H (fun X hX => ?_) (fun X => ?_)
    · rw [prod_support_neg_weightedSingleSum hV hs]; exact hX
    · rw [prod_weightedSingleSum hV hs]
  · intro v hv
    rw [support_weightedSingleSum hV hs, Finset.mem_image] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact hp0 i
  · rw [sum_weightedSingleSum hV hs]; exact h1
  · rw [sum_weightedSingleSum hV hs]; exact h2
  · intro j
    rw [sum_weightedSingleSum hV hs]; exact h3 j

end PadicSections.G.ThetaVarieties
