import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.Coefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningSeries

theorem off_fin (W : Finset ℂ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : ℂ, y ≠ 0 → ‖y‖ < ρ → y ∉ W := by
  have ho : IsOpen ((↑(W.erase 0) : Set ℂ)ᶜ) := (W.erase 0).finite_toSet.isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 ho 0 (by simp)
  refine ⟨ρ, hρ, fun y hy hn hW => ?_⟩
  have := hb (show y ∈ Metric.ball 0 ρ by simpa using hn)
  exact this (by simp [hy, hW])

theorem hs_shift (a : ℤ → ℂ) (K : ℕ) (h0 : ∀ j : ℤ, j < -(K : ℤ) → a j = 0) (x : ℂ) (hs : Summable fun ν : ℕ => a ((ν : ℤ) - K) * x ^ ν) (M : ℕ) (hM : K ≤ M) :
    HasSum (fun n : ℕ => a ((n : ℤ) - M) * x ^ n) (x ^ (M - K) * ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Nat.add_sub_cancel_left, ← hasSum_nat_add_iff' d]
  have z : ∑ i ∈ Finset.range d, a ((i : ℤ) - ((K + d : ℕ) : ℤ)) * x ^ i = 0 := Finset.sum_eq_zero fun i hi => by
    rw [h0 _ (by have := Finset.mem_range.1 hi; push_cast; omega), zero_mul]
  rw [z, sub_zero]
  have e : (fun n : ℕ => a (((n + d : ℕ) : ℤ) - ((K + d : ℕ) : ℤ)) * x ^ (n + d)) = fun n : ℕ => x ^ d * (a ((n : ℤ) - K) * x ^ n) := by
    funext n
    rw [show (((n + d : ℕ) : ℤ) - ((K + d : ℕ) : ℤ)) = (n : ℤ) - K by push_cast; ring, pow_add]; ring
  rw [e]
  exact hs.hasSum.mul_left (x ^ d)

theorem zp (x : ℂ) (hx : x ≠ 0) (N K : ℕ) (e : ℤ) (h : (K : ℤ) ≤ N + e) : x ^ ((N + e).toNat - K) = x ^ N * x ^ e * (x ^ K)⁻¹ := by
  rw [← zpow_natCast x N, ← zpow_natCast x K, ← _root_.zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx, ← zpow_natCast]
  congr 1; omega

theorem laurent_coeff_sum_eq (a : ℤ → ℂ) (K : ℕ) (h0 : ∀ j : ℤ, j < -(K : ℤ) → a j = 0) (ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν : ℕ => a ((ν : ℤ) - K) * x ^ ν)
    (n1 n2 : ℕ) (u t : ℕ → ℂ) (e e' : ℕ → ℤ)
    (h : ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → ((x ^ K)⁻¹ * ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν) * ∑ i ∈ Finset.range n1, u i * x ^ e i = ∑ b ∈ Finset.range n2, t b * x ^ e' b) :
    ∀ j : ℤ, ∑ i ∈ Finset.range n1, u i * a (j - e i) = ∑ b ∈ Finset.range n2, if e' b = j then t b else 0 := by
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (∀ i ∈ Finset.range n1, (K : ℤ) ≤ N + e i) ∧ ∀ b ∈ Finset.range n2, (0 : ℤ) ≤ N + e' b := by
    obtain ⟨s1, h1⟩ : ∃ s1, s1 = ∑ i ∈ Finset.range n1, (e i).natAbs := ⟨_, rfl⟩
    obtain ⟨s2, h2⟩ : ∃ s2, s2 = ∑ i ∈ Finset.range n2, (e' i).natAbs := ⟨_, rfl⟩
    refine ⟨K + s1 + s2, fun i hi => ?_, fun b hb => ?_⟩
    · have := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) hi
      rw [← h1] at this
      omega
    · have := Finset.single_le_sum (f := fun i => (e' i).natAbs) (fun _ _ => Nat.zero_le _) hb
      rw [← h2] at this
      omega
  obtain ⟨S, hS⟩ : ∃ S : ℂ → ℂ, S = fun x => ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν := ⟨_, rfl⟩
  have H1 : ∀ x : ℂ, ‖x‖ < ρ → HasSum (fun n : ℕ => (∑ i ∈ Finset.range n1, u i * a ((n : ℤ) - N - e i)) * x ^ n) (∑ i ∈ Finset.range n1, u i * (x ^ ((N + e i).toNat - K) * S x)) := by
    intro x hx
    have := hasSum_sum (s := Finset.range n1) (f := fun i (n : ℕ) => u i * (a ((n : ℤ) - N - e i) * x ^ n)) (a := fun i => u i * (x ^ ((N + e i).toNat - K) * S x)) fun i hi => by
      have h1 := hs_shift a K h0 x (hs x hx) (N + e i).toNat (by have := hN1 i hi; omega)
      rw [Int.toNat_of_nonneg (by have := hN1 i hi; omega)] at h1
      have e1 : ∀ n : ℕ, (n : ℤ) - (N + e i) = n - N - e i := fun n => by ring
      simp only [e1] at h1
      rw [hS]
      exact h1.mul_left (u i)
    have e2 : (fun n : ℕ => (∑ i ∈ Finset.range n1, u i * a ((n : ℤ) - N - e i)) * x ^ n) = fun n : ℕ => ∑ i ∈ Finset.range n1, u i * (a ((n : ℤ) - N - e i) * x ^ n) := by
      funext n; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [e2]; exact this
  have H2 : ∀ x : ℂ, HasSum (fun n : ℕ => (∑ b ∈ Finset.range n2, if e' b = (n : ℤ) - N then t b else 0) * x ^ n) (∑ b ∈ Finset.range n2, t b * x ^ (N + e' b).toNat) := by
    intro x
    have := hasSum_sum (s := Finset.range n2) (f := fun b (n : ℕ) => (if e' b = (n : ℤ) - N then t b else 0) * x ^ n) (a := fun b => t b * x ^ (N + e' b).toNat) fun b hb => by
      have h1 := hasSum_single (f := fun n : ℕ => (if e' b = (n : ℤ) - N then t b else 0) * x ^ n) (N + e' b).toNat fun n hn => by
        rw [if_neg (by have := hN2 b hb; omega), zero_mul]
      have h2 : e' b = (((N + e' b).toNat : ℕ) : ℤ) - N := by have := hN2 b hb; omega
      rw [if_pos h2] at h1
      exact h1
    have e2 : (fun n : ℕ => (∑ b ∈ Finset.range n2, if e' b = (n : ℤ) - N then t b else 0) * x ^ n) = fun n : ℕ => ∑ b ∈ Finset.range n2, (if e' b = (n : ℤ) - N then t b else 0) * x ^ n := by
      funext n; rw [Finset.sum_mul]
    rw [e2]; exact this
  have key : ∀ n : ℕ, (∑ i ∈ Finset.range n1, u i * a ((n : ℤ) - N - e i)) - (∑ b ∈ Finset.range n2, if e' b = (n : ℤ) - N then t b else 0) = 0 := by
    refine GeneralLinearForms.Proofs₂.RationalSeriesExtension.uniq _ ρ hρ (fun x hx => ?_) (fun x hx0 hx => ?_)
    · have := ((H1 x hx).sub (H2 x)).summable
      simpa only [sub_mul] using this
    · have h3 := ((H1 x hx).sub (H2 x)).tsum_eq
      simp only [← sub_mul] at h3
      rw [h3, sub_eq_zero]
      have h4 := h x hx0 hx
      rw [← show S x = ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν by rw [hS]] at h4
      calc _ = x ^ N * (((x ^ K)⁻¹ * S x) * ∑ i ∈ Finset.range n1, u i * x ^ e i) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [zp x hx0 N K (e i) (hN1 i hi)]; ring
        _ = x ^ N * ∑ b ∈ Finset.range n2, t b * x ^ e' b := by rw [h4]
        _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b hb => ?_
              have := zp x hx0 N 0 (e' b) (by simpa using hN2 b hb)
              rw [Nat.sub_zero, pow_zero, inv_one, mul_one] at this
              rw [this]; ring
  intro j
  by_cases hj : -(N : ℤ) ≤ j
  · have := key (j + N).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.1 this
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro b hb; rw [if_neg]; have := hN2 b hb; omega
    · intro i hi; rw [h0 _ (by have := hN1 i hi; omega), mul_zero]

end GeneralLinearForms.Proofs₂.LocalIntertwiningSeries
