import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

noncomputable section

namespace PadicSections
namespace G
namespace UniformiserDigits

open PadicSections.G.RamifiedWittVectors

theorem zlt {G : Type} [LinearOrderedCommGroupWithZero G] {γ : G} (h0 : γ ≠ 0) (h1 : γ < 1)
    {a b : ℤ} (hab : a < b) : γ ^ b < γ ^ a := by
  have hk : γ ^ (b - a) < 1 := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab.le)
    rw [hk, zpow_natCast]
    exact pow_lt_one₀ zero_le h1 (by omega)
  have he : γ ^ b = γ ^ a * γ ^ (b - a) := by
    rw [← zpow_add₀ h0]; congr 1; ring
  rw [he]
  have hpos : 0 < γ ^ a := zero_lt_iff.2 (zpow_ne_zero a h0)
  calc γ ^ a * γ ^ (b - a) < γ ^ a * 1 := mul_lt_mul_of_pos_left hk hpos
    _ = γ ^ a := mul_one _

theorem zpow_le_zpow_of_lt_one_of_le₂ {G : Type} [LinearOrderedCommGroupWithZero G] {γ : G} (h0 : γ ≠ 0) (h1 : γ < 1)
    {a b : ℤ} (hab : a ≤ b) : γ ^ b ≤ γ ^ a := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (zlt h0 h1 h).le

variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime]

theorem key (L : Subfield Ω) (w : ValuationSubring Ω) (t : Ω) (ht : IsUniformiserOfSubfield L w t) (e : Fin p → Ω)
    (he : ∀ i, e i ∈ L) (hne : ∃ i, e i ≠ 0) :
    w.valuation (∑ i, e i ^ p * t ^ (i : ℕ)) ≠ 0 ∧
      (w.valuation (∑ i, e i ^ p * t ^ (i : ℕ)) ≤ 1 → ∀ i, e i ∈ w) := by
  classical
  obtain ⟨-, ht0, ht1, hdisc⟩ := ht
  set γ := w.valuation t with hγ
  have hγ0 : γ ≠ 0 := by rw [hγ]; exact (Valuation.ne_zero_iff _).2 ht0
  let m : Fin p → ℤ := fun i => if h : e i = 0 then 0 else Classical.choose (hdisc (e i) (he i) h)
  have hm : ∀ i, e i ≠ 0 → w.valuation (e i) = γ ^ m i := by
    intro i h
    simp only [m, dif_neg h]
    exact Classical.choose_spec (hdisc (e i) (he i) h)
  let n : Fin p → ℤ := fun i => (p : ℤ) * m i + (i : ℕ)
  have hterm : ∀ i, e i ≠ 0 → w.valuation (e i ^ p * t ^ (i : ℕ)) = γ ^ n i := by
    intro i h
    rw [map_mul, map_pow, map_pow, hm i h, ← hγ]
    simp only [n]
    rw [zpow_add₀ hγ0, mul_comm (p : ℤ), zpow_mul, zpow_natCast, zpow_natCast]
  have hninj : ∀ i j, n i = n j → i = j := by
    intro i j hij
    simp only [n] at hij
    have hd : (p : ℤ) ∣ ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) := ⟨m i - m j, by linarith⟩
    have hlt : |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| < p := by
      rw [abs_sub_lt_iff]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    exact Fin.ext (by omega)
  set I := Finset.univ.filter (fun i => e i ≠ 0) with hI
  have hIne : I.Nonempty := by
    obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [hI, hi]⟩
  obtain ⟨j, hjI, hjmin⟩ := I.exists_min_image n hIne
  have hj0 : e j ≠ 0 := by simpa [hI] using hjI
  have hsum : w.valuation (∑ i, e i ^ p * t ^ (i : ℕ)) = γ ^ n j := by
    rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_univ j), hterm j hj0]
    intro i hi
    have hij : i ≠ j := by simpa using hi
    rw [hterm j hj0]
    by_cases h : e i = 0
    · rw [h, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul, map_zero]
      exact zero_lt_iff.2 (zpow_ne_zero _ hγ0)
    · rw [hterm i h]
      have hle : n j ≤ n i := hjmin i (by simp [hI, h])
      have hne' : n j ≠ n i := fun h' => hij (hninj j i h').symm
      exact zlt hγ0 ht1 (lt_of_le_of_ne hle hne')
  refine ⟨by rw [hsum]; exact zpow_ne_zero _ hγ0, ?_⟩
  intro hle i
  by_contra hi
  have hi0 : e i ≠ 0 := fun h => hi (h ▸ w.zero_mem)
  have hv : 1 < w.valuation (e i) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hi
  rw [hm i hi0] at hv
  have hmi : m i < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have := zpow_le_zpow_of_lt_one_of_le₂ hγ0 ht1 hc
    rw [zpow_zero] at this
    exact absurd hv (not_lt.2 this)
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hni : n i < 0 := by
    simp only [n]
    have : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    nlinarith
  have hnj : n j < 0 := lt_of_le_of_lt (hjmin i (by simp [hI, hi0])) hni
  have h1 : γ ^ (0 : ℤ) < γ ^ n j := zlt hγ0 ht1 hnj
  rw [zpow_zero, ← hsum] at h1
  exact absurd hle (not_le.2 h1)

end UniformiserDigits
end G
end PadicSections
