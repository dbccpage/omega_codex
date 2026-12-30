import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.Coefficients

open Finset

namespace GeneralLinearForms.Proofs₂.GammaVanishingCase

theorem hasSum_zpow_mul_shift (X : ℂ) (hX : X ≠ 0) (m : ℤ) (b : ℕ → ℂ) (hs : Summable fun j : ℕ => X ^ j * b j) :
    HasSum (fun e : ℤ => X ^ e * (if m ≤ e then b (e - m).toNat else 0)) (X ^ m * ∑' j : ℕ, X ^ j * b j) := by
  have hinj : Function.Injective (fun j : ℕ => m + (j : ℤ)) := fun a b h => by simpa using h
  have h1 : HasSum (fun j : ℕ => X ^ m * (X ^ j * b j)) (X ^ m * ∑' j : ℕ, X ^ j * b j) := hs.hasSum.mul_left _
  rw [← hinj.hasSum_iff]
  · convert h1 using 2 with j
    simp [zpow_add₀ hX, mul_assoc]
  · intro e he
    have : ¬ m ≤ e := fun h => he ⟨(e - m).toNat, by simp; omega⟩
    simp [this]

theorem hasSum_zpow_mul_single (X : ℂ) (m : ℤ) (d : ℂ) : HasSum (fun e : ℤ => X ^ e * (if m = e then d else 0)) (X ^ m * d) := by
  have := hasSum_single (f := fun e : ℤ => X ^ e * (if m = e then d else 0)) m (fun e he => by simp [Ne.symm he])
  simpa using this

theorem zero_of (D : ℤ → ℂ) (M : ℕ) (hD : ∀ e < -(M : ℤ), D e = 0) (r : ℝ) (hr : 0 < r)
    (h : ∀ X : ℂ, X ≠ 0 → ‖X‖ < r → HasSum (fun e : ℤ => X ^ e * D e) 0) : ∀ e, D e = 0 := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - M) := fun a b h => by simpa using h
  have key : ∀ X : ℂ, X ≠ 0 → ‖X‖ < r → HasSum (fun ν : ℕ => D ((ν : ℤ) - M) * X ^ ν) 0 := by
    intro X hX hXr
    have h1 := h X hX hXr
    rw [← hinj.hasSum_iff] at h1
    · have h2 := h1.mul_left (X ^ M)
      rw [mul_zero] at h2
      have ef : (fun ν : ℕ => D ((ν : ℤ) - M) * X ^ ν) = fun i => X ^ M * ((fun e : ℤ => X ^ e * D e) ∘ fun j : ℕ => (j : ℤ) - M) i := by
        funext ν
        simp only [Function.comp]
        rw [zpow_sub₀ hX, zpow_natCast, zpow_natCast]
        field_simp
      rw [ef]; exact h2
    · intro e he
      have : e < -(M : ℤ) := by
        by_contra hc
        exact he ⟨(e + M).toNat, by simp; omega⟩
      simp [hD e this]
  have hu := GeneralLinearForms.Proofs₂.RationalSeriesExtension.uniq (fun ν : ℕ => D ((ν : ℤ) - M)) r hr (fun x hx => by
    by_cases h0 : x = 0
    · subst h0
      exact summable_of_ne_finset_zero (s := {0}) fun ν hν => by
        have : ν ≠ 0 := by simpa using hν
        simp [this]
    · exact (key x h0 hx).summable) (fun x h0 hx => (key x h0 hx).tsum_eq)
  intro e
  by_cases he : e < -(M : ℤ)
  · exact hD e he
  · have := hu (e + M).toNat
    have h2 : (((e + M).toNat : ℕ) : ℤ) - M = e := by omega
    rw [h2] at this; exact this

theorem coef (A : ℤ → ℂ) (e₀ : ℤ) (hA : ∀ e < e₀, A e = 0) {N N' : ℕ} (m : Fin N → ℤ) (b : Fin N → ℕ → ℂ) (m' : Fin N' → ℤ) (d : Fin N' → ℂ)
    (r : ℝ) (hr : 0 < r) (hs : ∀ X : ℂ, X ≠ 0 → ‖X‖ < r → ∀ i, Summable fun j : ℕ => X ^ j * b i j)
    (h : ∀ X : ℂ, X ≠ 0 → ‖X‖ < r → HasSum (fun e : ℤ => X ^ e * A e) (∑ i, X ^ m i * ∑' j : ℕ, X ^ j * b i j + ∑ i, X ^ m' i * d i)) :
    ∀ e, A e = ∑ i, (if m i ≤ e then b i (e - m i).toNat else 0) + ∑ i, if m' i = e then d i else 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (|e₀| + ∑ i, |m i| + ∑ i, |m' i|).toNat := ⟨_, rfl⟩
  have s1 : ∀ i, |m i| ≤ ∑ i, |m i| := fun i => single_le_sum (f := fun i => |m i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have s2 : ∀ i, |m' i| ≤ ∑ i, |m' i| := fun i => single_le_sum (f := fun i => |m' i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have p1 : 0 ≤ ∑ i, |m i| := sum_nonneg fun _ _ => abs_nonneg _
  have p2 : 0 ≤ ∑ i, |m' i| := sum_nonneg fun _ _ => abs_nonneg _
  have hz := zero_of (fun e => A e - (∑ i, (if m i ≤ e then b i (e - m i).toNat else 0) + ∑ i, if m' i = e then d i else 0)) M (fun e he => by
    have a0 := neg_abs_le e₀
    have hMz : (M : ℤ) = |e₀| + ∑ i, |m i| + ∑ i, |m' i| := by
      rw [hM]; exact Int.toNat_of_nonneg (by have := abs_nonneg e₀; omega)
    rw [hA e (by have := abs_nonneg e₀; omega)]
    have t1 : ∑ i, (if m i ≤ e then b i (e - m i).toNat else 0) = 0 := sum_eq_zero fun i _ => by
      rw [if_neg]; have := s1 i; have := neg_abs_le (m i); have := abs_nonneg e₀; omega
    have t2 : ∑ i, (if m' i = e then d i else 0) = 0 := sum_eq_zero fun i _ => by
      rw [if_neg]; have := s2 i; have := neg_abs_le (m' i); have := abs_nonneg e₀; omega
    rw [t1, t2]; simp) r hr (fun X hX hXr => by
    have h1 := h X hX hXr
    have h2 : HasSum (fun e : ℤ => X ^ e * (∑ i, (if m i ≤ e then b i (e - m i).toNat else 0) + ∑ i, if m' i = e then d i else 0))
        (∑ i, X ^ m i * ∑' j : ℕ, X ^ j * b i j + ∑ i, X ^ m' i * d i) := by
      have u1 := hasSum_sum (s := univ) fun i _ => hasSum_zpow_mul_shift X hX (m i) (b i) (hs X hX hXr i)
      have u2 := hasSum_sum (s := univ) fun i (_ : i ∈ univ) => hasSum_zpow_mul_single X (m' i) (d i)
      convert u1.add u2 using 2 with e
      rw [mul_add, mul_sum, mul_sum]
    have h3 := h1.sub h2
    rw [sub_self] at h3
    simp only [← mul_sub] at h3
    exact h3)
  intro e
  exact sub_eq_zero.1 (hz e)

end GeneralLinearForms.Proofs₂.GammaVanishingCase
