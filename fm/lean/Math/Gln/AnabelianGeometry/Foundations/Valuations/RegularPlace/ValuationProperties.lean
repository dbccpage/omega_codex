import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RegularPlace.TrivialCase
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.FromCharacters
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace NormalisedValuationTameInertia

variable {K : Type} [Field K]

def adj (p : ℕ) (s : Finset (HE.Cl K)) : IntermediateField K (HE.Cl K) :=
  IntermediateField.adjoin K ({a | IsFrobeniusPeriodicConstant p (HE.Cl K) a} ∪ (s : Set (HE.Cl K)))

theorem adj_mono (p : ℕ) {s s' : Finset (HE.Cl K)} (h : s ⊆ s') : adj p s ≤ adj p s' :=
  IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_right _ (by exact_mod_cast h))

theorem mem_adj (p : ℕ) {s : Finset (HE.Cl K)} {f : HE.Cl K} (h : f ∈ s) : f ∈ adj p s :=
  IntermediateField.subset_adjoin _ _ (Or.inr h)

theorem const_adj (p : ℕ) (s : Finset (HE.Cl K)) {a : HE.Cl K} (h : a ∈ HE.kSet (K := K) p) :
    a ∈ adj p s :=
  IntermediateField.subset_adjoin _ _ (Or.inl h)

theorem param_ne {W : ValuationSubring (HE.Cl K)} {F : IntermediateField K (HE.Cl K)} {t z : HE.Cl K}
    (hdisc : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n) (ht : W.valuation t < 1)
    (hz : z ∈ F) (hz0 : z ≠ 0) (hzl : W.valuation z < 1) :
    t ≠ 0 ∧ ∃ e : ℕ, 0 < e ∧ W.valuation z = W.valuation t ^ (e : ℤ) := by
  obtain ⟨n, hn⟩ := hdisc z hz hz0
  have hWz : W.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    rcases eq_or_ne n 0 with h | h
    · rw [h, zpow_zero] at hn; rw [hn] at hzl; exact lt_irrefl _ hzl
    · rw [zero_zpow n h] at hn; exact hWz hn
  refine ⟨ht0, n.toNat, ?_, ?_⟩
  · have hpos : 0 < W.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0)
    have : W.valuation t ^ n < W.valuation t ^ (0 : ℤ) := by rw [← hn, zpow_zero]; exact hzl
    rw [zpow_lt_zpow_iff_right_of_lt_one₀ hpos ht] at this
    omega
  · have hpos : 0 < W.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0)
    have : W.valuation t ^ n < W.valuation t ^ (0 : ℤ) := by rw [← hn, zpow_zero]; exact hzl
    rw [zpow_lt_zpow_iff_right_of_lt_one₀ hpos ht] at this
    rw [hn, Int.toNat_of_nonneg this.le]

theorem repAll (p : ℕ) {W : ValuationSubring (HE.Cl K)}
    (hT : ∀ s : Finset (HE.Cl K), ∃ t : HE.Cl K, t ∈ adj p s ∧ W.valuation t < 1 ∧
      ∀ x ∈ adj p s, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n)
    {s0 : Finset (HE.Cl K)} {t0 : HE.Cl K} (h0 : t0 ∈ adj p s0) (ht0 : W.valuation t0 < 1)
    (ht00 : t0 ≠ 0) {f : HE.Cl K} (hf : f ≠ 0) : ∃ q, Rep W t0 f q := by
  classical
  obtain ⟨t, htm, htl, hd⟩ := hT (insert f s0)
  have h0' : t0 ∈ adj p (insert f s0) := adj_mono p (Finset.subset_insert f s0) h0
  obtain ⟨-, e, he, hte⟩ := param_ne hd htl h0' ht00 ht0
  obtain ⟨n, hn⟩ := hd f (mem_adj p (Finset.mem_insert_self f s0)) hf
  refine ⟨_, n, e, he, rfl, ?_⟩
  rw [hn, hte, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

open Classical in
def vS (W : ValuationSubring (HE.Cl K)) (t0 : HE.Cl K) (f : HE.Cl K) : ℚ :=
  if f = 0 then 1 else normalisedRatValuation W t0 f

theorem vS_mul_and_min_le_add (p : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] {W : ValuationSubring (HE.Cl K)}
    (hT : ∀ s : Finset (HE.Cl K), ∃ t : HE.Cl K, t ∈ adj p s ∧ W.valuation t < 1 ∧
      ∀ x ∈ adj p s, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n)
    {s0 : Finset (HE.Cl K)} {t0 : HE.Cl K} (h0 : t0 ∈ adj p s0) (ht0 : W.valuation t0 < 1)
    (ht00 : t0 ≠ 0) :
    (∀ f : HE.Cl K, f ≠ 0 → W.valuation f < 1 → 0 < vS W t0 f) ∧
    (∀ f : HE.Cl K, f ≠ 0 → f ∈ W → 0 ≤ vS W t0 f) ∧
    (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → vS W t0 (a * b) = vS W t0 a + vS W t0 b) ∧
    (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      min (vS W t0 a) (vS W t0 b) ≤ vS W t0 (a + b)) ∧
    (∀ a ∈ HE.kSet (K := K) p, a ≠ 0 → vS W t0 a = 0) := by
  have hR := fun {f : HE.Cl K} (hf : f ≠ 0) => repAll p hT h0 ht0 ht00 hf
  refine ⟨fun f hf hl => ?_, fun f hf hm => ?_, fun a b ha hb => ?_, fun a b ha hb hab => ?_,
    fun a ha ha0 => ?_⟩
  · rw [vS, if_neg hf]; exact normalisedRatValuation_pos ht0 ht00 (hR hf) hl
  · rw [vS, if_neg hf]
    exact vq_nonneg_of_valuation_le_one ht0 ht00 (hR hf) ((W.valuation_le_one_iff f).2 hm)
  · rw [vS, vS, vS, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb]
    exact normalisedRatValuation_mul ht0 ht00 (hR ha) (hR hb)
  · rw [vS, vS, vS, if_neg ha, if_neg hb, if_neg hab]
    rcases le_total (W.valuation a) (W.valuation b) with h | h
    · have hm : W.valuation (a + b) ≤ W.valuation b :=
        le_trans (Valuation.map_add _ a b) (max_le h le_rfl)
      exact le_trans (min_le_right _ _) (vq_le_vq_of_valuation_le ht0 ht00 (hR hab) (hR hb) hm)
    · have hm : W.valuation (a + b) ≤ W.valuation a :=
        le_trans (Valuation.map_add _ a b) (max_le le_rfl h)
      exact le_trans (min_le_left _ _) (vq_le_vq_of_valuation_le ht0 ht00 (hR hab) (hR ha) hm)
  · haveI : Fact p.Prime := ⟨hp⟩
    rw [vS, if_neg ha0, normalisedRatValuation_eq ht0 ht00 (m := 0) (b := 1) one_pos
      (by rw [pow_one, zpow_zero]; exact HE.valuation_of_mem_kSet p W ha ha0)]
    simp

end NormalisedValuationTameInertia
end G
end PadicSections
