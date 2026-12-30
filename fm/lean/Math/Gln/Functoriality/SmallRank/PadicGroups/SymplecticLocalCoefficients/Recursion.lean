import Mathlib
namespace LocalCoefficients.SymplecticLocalCoefficients
open Finset
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {y q w : R} {θ : ℕ → R} {F : ℕ → M} {N : ℕ}
theorem recur (hq : q * w = 1) (hN : 0 < N) (inv : ∀ k < 2 * N, θ k * θ (2 * N - 1 - k) = 1) (F0 : F 0 = 0)
    (e0 : θ 0 • F 1 = y • F 1)
    (lo : ∀ k < N, (y - θ k) • F (k + 1) = (y - w * θ k) • F k)
    (hi : ∀ m, 1 ≤ m → m ≤ N → (y - θ (N - 1 + m)) • F (N + m) = (y - w * θ (N - 1 + m)) • F (N - 1 + m) +
      ((q - 1) * w ^ m) • (F (N - m + 1) - w • F (N - m))) :
    ((q * y ^ 2 - 1) * (y * ∏ i ∈ Ico 1 (2 * N), (y - θ i))) • F (2 * N) =
      ((q * y ^ 2 - 1) * (w * ((q * y - 1) * (y + 1)) * ∏ i ∈ Ico 1 (2 * N - 1), (y - w * θ i))) • F 1 := by
  have L : ∀ k < N, (∏ i ∈ Ico 1 (k + 1), (y - θ i)) • F (k + 1) = (∏ i ∈ Ico 1 (k + 1), (y - w * θ i)) • F 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      simp only [prod_Ico_succ_top (show 1 ≤ k + 1 by omega)]
      linear_combination (norm := module) (∏ i ∈ Ico 1 (k + 1), (y - θ i)) • lo _ h + (y - w * θ (k + 1)) • ih (by omega)
  have H : ∀ m, m + 1 ≤ N → ((q * y ^ 2 - 1) * ∏ i ∈ Ico 1 (N + m), (y - θ i)) • F (N + m) =
      ((∏ i ∈ Ico 1 (N - m), (y - w * θ i)) * ((q * y - 1) * (y + 1) * ∏ i ∈ Ico (N - m) (N + m), (y - w * θ i) -
        (q - 1) * y * w ^ m * ∏ i ∈ Ico (N - m) (N + m), (y - θ i))) • F 1 := fun m => by
    induction m with
    | zero =>
      intro _
      have := L (N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega] at this
      simp only [add_zero, Nat.sub_zero, Ico_self, prod_empty]
      linear_combination (norm := module) (q * y ^ 2 - 1) • this
    | succ m ih =>
      intro h
      obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 + (m + 1) := ⟨N - m - 2, by omega⟩
      have ih := ih (by omega)
      have h1 := hi (m + 1) (by omega) (by omega)
      have h2 := lo (j + 1) (by omega)
      have h3 := L j (by omega)
      have h4 := inv (j + 1) (by omega)
      have e1 : j + 1 + (m + 1) - m = j + 1 + 1 := by omega
      have e2 : j + 1 + (m + 1) - (m + 1) = j + 1 := by omega
      have e3 : j + 1 + (m + 1) - 1 + (m + 1) = j + 1 + (m + 1) + m := by omega
      have e4 : 2 * (j + 1 + (m + 1)) - 1 - (j + 1) = j + 1 + (m + 1) + m := by omega
      rw [e1] at ih; rw [e2, e3] at h1; rw [e4] at h4
      rw [e2]
      rw [show j + 1 + (m + 1) + (m + 1) = j + 1 + (m + 1) + m + 1 from rfl] at h1 ⊢
      generalize hk : j + 1 + (m + 1) + m = k at *
      have k1 : j + 1 + 1 ≤ k := by omega
      rw [← prod_Ico_consecutive _ (show 1 ≤ j + 1 + 1 by omega) k1, prod_Ico_succ_top (show 1 ≤ j + 1 by omega),
        prod_Ico_succ_top (show 1 ≤ j + 1 by omega)] at ih
      rw [← prod_Ico_consecutive _ (show 1 ≤ j + 1 by omega) (show j + 1 ≤ k + 1 by omega)]
      simp only [prod_Ico_succ_top (show j + 1 ≤ k by omega), prod_eq_prod_Ico_succ_bot (show j + 1 < k by omega)]
      generalize ∏ i ∈ Ico (j + 1 + 1) k, (y - θ i) = B at *
      generalize ∏ i ∈ Ico (j + 1 + 1) k, (y - w * θ i) = A at *
      generalize ∏ i ∈ Ico 1 (j + 1), (y - θ i) = B0 at *
      generalize ∏ i ∈ Ico 1 (j + 1), (y - w * θ i) = A0 at *
      generalize θ k = b at *
      generalize θ (j + 1) = a at *
      have key : (q * y ^ 2 - 1) * ((q - 1) * w ^ (m + 1) * (y - w * y)) - (q - 1) * y * w ^ m * ((y - w * a) * (y - w * b)) =
          -((q - 1) * y * w ^ (m + 1) * ((y - a) * (y - b))) := by
        linear_combination ((q - 1) * y * w ^ m * (w - w ^ 2)) * h4 + ((q - 1) * y * w ^ m * (y ^ 2 - w * y ^ 2)) * hq
      linear_combination (norm := module) ((q * y ^ 2 - 1) * B0 * (y - a) * B) • h1 + (y - w * b) • ih +
        ((q * y ^ 2 - 1) * B0 * B * ((q - 1) * w ^ (m + 1))) • h2 +
        ((q * y ^ 2 - 1) * B * ((q - 1) * w ^ (m + 1) * (y - w * y))) • h3 + congrArg (fun c => (A0 * B * c) • F 1) key
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h0 := H m le_rfl
  have h1 := hi (m + 1) (by omega) le_rfl
  have h4 := inv 0 (by omega)
  rw [show 2 * (m + 1) - 1 = m + 1 + m by omega] at *
  rw [show m + 1 - 1 + (m + 1) = m + 1 + m by omega, Nat.sub_self, F0, ← add_assoc] at h1
  rw [show m + 1 - m = 1 by omega, Ico_self, prod_empty] at h0
  rw [show 2 * (m + 1) = m + 1 + m + 1 by omega, prod_Ico_succ_top (by omega)]
  rw [Nat.sub_zero] at h4
  generalize ∏ i ∈ Ico 1 (m + 1 + m), (y - θ i) = B at *
  generalize ∏ i ∈ Ico 1 (m + 1 + m), (y - w * θ i) = A at *
  generalize θ (m + 1 + m) = b at *
  have e1 : (y * (y - w * b)) • F 1 = (w * (q * y ^ 2 - 1)) • F 1 := by
    linear_combination (norm := module) (w * b) • e0 - congrArg (fun c => (w * c) • F 1) h4 -
      congrArg (fun c => (y ^ 2 * c) • F 1) hq
  linear_combination (norm := module) ((q * y ^ 2 - 1) * y * B) • h1 + (y * (y - w * b)) • h0 +
    ((q * y - 1) * (y + 1) * A - (q - 1) * y * w ^ m * B) • e1
end LocalCoefficients.SymplecticLocalCoefficients
