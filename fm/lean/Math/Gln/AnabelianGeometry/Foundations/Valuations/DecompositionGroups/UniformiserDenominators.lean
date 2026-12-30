import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Discrete
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.FrobeniusCongruence

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open RamifiedWittVectors

section
variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [hc : CharP (HE.Cl K) p]

theorem exists_eq_uniformizer_mul_of_valuation_lt_one (F : Subfield (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) {u : HE.Cl K}
    (hu : IsUniformiserOfSubfield F w u) (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1)
    {b : HE.Cl K} (hb : b ∈ IntegralConstantSubring p F w) (hv : w.valuation b < 1) :
    ∃ b' ∈ IntegralConstantSubring p F w, w.valuation b = w.valuation u * w.valuation b' := by
  obtain ⟨j, hj, h⟩ := exists_frobenius_pow_sub_eq_uniformizer_mul F w hu hres hb
  obtain ⟨c, hcR, e⟩ := h 1 le_rfl
  rw [mul_one] at e
  refine ⟨c, hcR, ?_⟩
  have hN : 2 ≤ p ^ j := le_trans hp.out.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos hj)
  have hfac : b ^ p ^ j - b = b * (b ^ (p ^ j - 1) - 1) := by
    have : b ^ p ^ j = b * b ^ (p ^ j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  have h1 : w.valuation (b ^ (p ^ j - 1)) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le hv (by omega)
  have hunit : w.valuation (b ^ (p ^ j - 1) - 1) = 1 := by
    rw [Valuation.map_sub_swap]; exact Valuation.map_one_sub_of_lt _ h1
  rw [← map_mul, ← e, hfac, map_mul, hunit, mul_one]

theorem valuation_eq_uniformizer_pow_of_lower_bound (F : Subfield (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) {u : HE.Cl K}
    (hu : IsUniformiserOfSubfield F w u) (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1) :
    ∀ n : ℕ, ∀ b ∈ IntegralConstantSubring p F w, b ≠ 0 → w.valuation u ^ n ≤ w.valuation b →
      ∃ m : ℕ, w.valuation b = w.valuation u ^ m := by
  have hu0 : w.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu.2.1
  intro n
  induction n with
  | zero =>
    intro b hb _ hle
    refine ⟨0, ?_⟩
    rw [pow_zero] at hle ⊢
    exact le_antisymm ((w.valuation_le_one_iff b).2 (mem_of_mem_integralConstantSubring F w hb)) hle
  | succ n ih =>
    intro b hb hb0 hle
    by_cases h1 : w.valuation b = 1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    have hlt : w.valuation b < 1 := lt_of_le_of_ne ((w.valuation_le_one_iff b).2 (mem_of_mem_integralConstantSubring F w hb)) h1
    obtain ⟨b', hb', e⟩ := exists_eq_uniformizer_mul_of_valuation_lt_one F w hu hres hb hlt
    have hb'0 : b' ≠ 0 := by
      rintro rfl
      rw [map_zero, mul_zero] at e
      exact hb0 ((Valuation.zero_iff _).1 e)
    have hle' : w.valuation u ^ n ≤ w.valuation b' := by
      rw [e, pow_succ'] at hle
      exact le_of_mul_le_mul_left hle (zero_lt_iff.2 hu0)
    obtain ⟨m, hm⟩ := ih b' hb' hb'0 hle'
    exact ⟨m + 1, by rw [e, hm, pow_succ']⟩

omit hp hc in
theorem exists_uniformizer_pow_mul_mem₂ (F : Subfield (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) {u : HE.Cl K}
    (hu : IsUniformiserOfSubfield F w u) {x : HE.Cl K} (hx : x ∈ Subring.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) :
    ∃ k : ℕ, u ^ k * x ∈ IntegralConstantSubring p F w := by
  have huw : u ∈ w := (w.valuation_le_one_iff u).1 hu.2.2.1.le
  have huR : u ∈ IntegralConstantSubring p F w := Subring.subset_closure (Or.inl ⟨hu.1, huw⟩)
  have hu0 : w.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu.2.1
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hxF | hxk
    · by_cases hx0 : x = 0
      · exact ⟨0, by rw [hx0, mul_zero]; exact (IntegralConstantSubring p F w).zero_mem⟩
      obtain ⟨m, hm⟩ := hu.2.2.2 x hxF hx0
      refine ⟨(-m).toNat, Subring.subset_closure (Or.inl ⟨F.mul_mem (F.pow_mem hu.1 _) hxF, ?_⟩)⟩
      apply (w.valuation_le_one_iff _).1
      rw [map_mul, map_pow, hm, ← zpow_natCast, ← zpow_add₀ hu0]
      have h2 := UniformiserDigits.zpow_le_zpow_of_lt_one_of_le₂ hu0 hu.2.2.1 (a := 0) (b := (((-m).toNat : ℕ) : ℤ) + m) (by omega)
      rwa [zpow_zero] at h2
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Subring.subset_closure (Or.inr hxk)⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact (IntegralConstantSubring p F w).zero_mem⟩
  | one => exact ⟨0, by rw [mul_one, pow_zero]; exact (IntegralConstantSubring p F w).one_mem⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨k1, h1⟩ := ihx
    obtain ⟨k2, h2⟩ := ihy
    refine ⟨k1 + k2, ?_⟩
    have e : u ^ (k1 + k2) * (x + y) = u ^ k2 * (u ^ k1 * x) + u ^ k1 * (u ^ k2 * y) := by ring
    rw [e]
    exact (IntegralConstantSubring p F w).add_mem ((IntegralConstantSubring p F w).mul_mem ((IntegralConstantSubring p F w).pow_mem huR _) h1)
      ((IntegralConstantSubring p F w).mul_mem ((IntegralConstantSubring p F w).pow_mem huR _) h2)
  | neg x _ ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k, by rw [mul_neg]; exact (IntegralConstantSubring p F w).neg_mem h⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨k1, h1⟩ := ihx
    obtain ⟨k2, h2⟩ := ihy
    refine ⟨k1 + k2, ?_⟩
    have e : u ^ (k1 + k2) * (x * y) = (u ^ k1 * x) * (u ^ k2 * y) := by ring
    rw [e]
    exact (IntegralConstantSubring p F w).mul_mem h1 h2

end

end AffineCurveCorrespondences
end G
end PadicSections
