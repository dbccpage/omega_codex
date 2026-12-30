import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.DiscreteStatement
import Gln.AnabelianGeometry.Foundations.Valuations.OrderBounds.UniformiserDigits

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open RamifiedWittVectors

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [hc : CharP (HE.Cl K) p]

def IntegralConstantSubring (p : ℕ) (F : Subfield (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) : Subring (HE.Cl K) :=
  Subring.closure ({x | x ∈ F ∧ x ∈ w} ∪ HE.kSet (K := K) p)

omit hc in
theorem mem_of_mem_integralConstantSubring (F : Subfield (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) {x : HE.Cl K}
    (hx : x ∈ IntegralConstantSubring p F w) : x ∈ w := by
  refine (Subring.closure_le (t := w.toSubring)).2 ?_ hx
  rintro y (⟨-, hy⟩ | hy)
  · exact hy
  · exact constant_mem_valuationSubring₃ w hy

omit hp hc in
theorem forall_pow_pow_mul_eq_self {c : HE.Cl K} {n : ℕ} (h : c ^ p ^ n = c) : ∀ i, c ^ p ^ (n * i) = c := by
  intro i
  induction i with
  | zero => simp
  | succ i ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]

theorem neg_pow_prime_pow (a : HE.Cl K) (n : ℕ) : (-a) ^ p ^ n = -(a ^ p ^ n) := by
  have := map_neg (iterateFrobenius (HE.Cl K) p n) a
  simpa [iterateFrobenius_def] using this

theorem exists_pow_pow_mul_sub_eq_mul {R : Subring (HE.Cl K)} {u b b' : HE.Cl K} (hu : u ∈ R) (hb' : b' ∈ R) {j : ℕ}
    (h : b ^ p ^ j - b = u * b') : ∀ i, 1 ≤ i → ∃ c ∈ R, b ^ p ^ (j * i) - b = u * c := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨b', hb', by simpa using h⟩
  | succ i hi ih =>
    obtain ⟨c, hcR, hc'⟩ := ih
    refine ⟨b' + u ^ (p ^ j - 1) * c ^ p ^ j, R.add_mem hb' (R.mul_mem (R.pow_mem hu _) (R.pow_mem hcR _)), ?_⟩
    have hbi : b ^ p ^ (j * i) = b + u * c := by rw [← hc']; ring
    have e1 : b ^ p ^ (j * (i + 1)) = (b ^ p ^ (j * i)) ^ p ^ j := by
      rw [← pow_mul, ← pow_add, mul_add, mul_one]
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.out.pos
    have e2 : u ^ p ^ j = u * u ^ (p ^ j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e1, hbi, add_pow_char_pow, mul_pow, e2]
    linear_combination h

theorem exists_frobenius_pow_sub_eq_uniformizer_mul (F : Subfield (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) {u : HE.Cl K}
    (hu : IsUniformiserOfSubfield F w u) (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1)
    {b : HE.Cl K} (hb : b ∈ IntegralConstantSubring p F w) :
    ∃ j, 1 ≤ j ∧ ∀ i, 1 ≤ i → ∃ c ∈ IntegralConstantSubring p F w, b ^ p ^ (j * i) - b = u * c := by
  have huw : u ∈ w := (w.valuation_le_one_iff u).1 hu.2.2.1.le
  have huR : u ∈ IntegralConstantSubring p F w := Subring.subset_closure (Or.inl ⟨hu.1, huw⟩)
  have hu0 : w.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu.2.1
  have hb' : b ∈ Subring.closure ({x | x ∈ F ∧ x ∈ w} ∪ HE.kSet (K := K) p) := hb
  clear hb
  induction hb' using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨hxF, hxw⟩ | ⟨n, hn, hcn⟩
    · obtain ⟨c, ⟨n, hn, hcn⟩, hcv⟩ := hres x hxw
      refine ⟨n, hn, fun i hi => ?_⟩
      have hcN : c ^ p ^ (n * i) = c := forall_pow_pow_mul_eq_self hcn i
      have hy : x ^ p ^ (n * i) - x = (x - c) ^ p ^ (n * i) - (x - c) := by
        rw [sub_pow_char_pow, hcN]; ring
      have hyF : x ^ p ^ (n * i) - x ∈ F := F.sub_mem (F.pow_mem hxF _) hxF
      have hN : p ^ (n * i) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
      have hv : w.valuation (x ^ p ^ (n * i) - x) < 1 := by
        rw [hy]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hcv)
        rw [map_pow]
        exact pow_lt_one₀ zero_le hcv hN
      by_cases h0 : x ^ p ^ (n * i) - x = 0
      · exact ⟨0, (IntegralConstantSubring p F w).zero_mem, by rw [h0, mul_zero]⟩
      obtain ⟨m, hm⟩ := hu.2.2.2 _ hyF h0
      have hm1 : 1 ≤ m := by
        by_contra hlt
        have h1 := UniformiserDigits.zpow_le_zpow_of_lt_one_of_le₂ hu0 hu.2.2.1 (a := m) (b := 0) (by omega)
        rw [zpow_zero, ← hm] at h1
        exact absurd (lt_of_lt_of_le hv h1) (lt_irrefl _)
      refine ⟨(x ^ p ^ (n * i) - x) / u, Subring.subset_closure (Or.inl ⟨F.div_mem hyF hu.1, ?_⟩), ?_⟩
      · apply (w.valuation_le_one_iff _).1
        rw [map_div₀, hm, div_eq_mul_inv, ← zpow_sub_one₀ hu0]
        have h2 := UniformiserDigits.zpow_le_zpow_of_lt_one_of_le₂ hu0 hu.2.2.1 (a := 0) (b := m - 1) (by omega)
        rwa [zpow_zero] at h2
      · field_simp [hu.2.1]
    · exact ⟨n, hn, fun i _ => ⟨0, (IntegralConstantSubring p F w).zero_mem, by rw [forall_pow_pow_mul_eq_self hcn i]; ring⟩⟩
  | zero => exact ⟨1, le_rfl, fun i _ => ⟨0, (IntegralConstantSubring p F w).zero_mem,
      by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]; ring⟩⟩
  | one => exact ⟨1, le_rfl, fun i _ => ⟨0, (IntegralConstantSubring p F w).zero_mem, by rw [one_pow]; ring⟩⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨j1, hj1, h1⟩ := ihx
    obtain ⟨j2, hj2, h2⟩ := ihy
    refine ⟨j1 * j2, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), fun i hi => ?_⟩
    obtain ⟨c1, hc1, e1⟩ := h1 (j2 * i) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    obtain ⟨c2, hc2, e2⟩ := h2 (j1 * i) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    have q1 : j1 * (j2 * i) = j1 * j2 * i := by ring
    have q2 : j2 * (j1 * i) = j1 * j2 * i := by ring
    rw [q1] at e1
    rw [q2] at e2
    refine ⟨c1 + c2, (IntegralConstantSubring p F w).add_mem hc1 hc2, ?_⟩
    rw [add_pow_char_pow]
    linear_combination e1 + e2
  | neg x hx ih =>
    obtain ⟨j, hj, h⟩ := ih
    refine ⟨j, hj, fun i hi => ?_⟩
    obtain ⟨c, hcR, e⟩ := h i hi
    refine ⟨-c, (IntegralConstantSubring p F w).neg_mem hcR, ?_⟩
    rw [neg_pow_prime_pow]
    linear_combination -e
  | mul x y hx hy ihx ihy =>
    obtain ⟨j1, hj1, h1⟩ := ihx
    obtain ⟨j2, hj2, h2⟩ := ihy
    refine ⟨j1 * j2, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), fun i hi => ?_⟩
    obtain ⟨c1, hc1, e1⟩ := h1 (j2 * i) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    obtain ⟨c2, hc2, e2⟩ := h2 (j1 * i) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    have q1 : j1 * (j2 * i) = j1 * j2 * i := by ring
    have q2 : j2 * (j1 * i) = j1 * j2 * i := by ring
    rw [q1] at e1
    rw [q2] at e2
    have hxR : x ∈ IntegralConstantSubring p F w := hx
    have hyR : y ∈ IntegralConstantSubring p F w := hy
    refine ⟨c1 * y + x * c2 + u * c1 * c2, ?_, ?_⟩
    · exact (IntegralConstantSubring p F w).add_mem ((IntegralConstantSubring p F w).add_mem ((IntegralConstantSubring p F w).mul_mem hc1 hyR)
        ((IntegralConstantSubring p F w).mul_mem hxR hc2)) ((IntegralConstantSubring p F w).mul_mem ((IntegralConstantSubring p F w).mul_mem huR hc1) hc2)
    · rw [mul_pow]
      linear_combination (y ^ p ^ (j1 * j2 * i)) * e1 + (x + u * c1) * e2

end AffineCurveCorrespondences
end G
end PadicSections
