import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Statement

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.MarkedPrimeParameters
open Index

variable {I : Index} {X : Primes} (L : MarkedPrimeParameters I X) {a b : I.K}

structure Mild (a : I.K) : Prop where
  pos : 0 < a
  pow_le (n : ℕ) : a ^ n ≤ L.P

structure Slight (a : I.K) : Prop where
  pos : 0 < a
  pow_le : ∃ n : ℕ, a ^ n * L.P ≤ 1

theorem large_ℓ : L.ℓ.Large := L.large
theorem ℓ_le_P : L.ℓ ≤ L.P := by simpa using L.mild 1
theorem large_P : L.P.Large := L.large_ℓ.mono L.ℓ_le_P
theorem ℓ_pos : 0 < L.ℓ := L.large_ℓ.pos
theorem P_pos : 0 < L.P := L.large_P.pos
theorem w_pos : 0 < L.w := one_pos.trans_le L.one_le_w

theorem large_w : L.w.Large :=
  (((L.large_P.pow three_ne_zero).mono L.wide).of_pow (K.log_nonneg L.one_le_w)).mono
    (by linarith [K.log_le_sub_one L.w_pos])

theorem pow_le_w (C n : ℕ) : C * L.P ^ n ≤ L.w := by
  have := L.P_pos
  have h : L.P ≤ L.w.log ^ 4 := (le_self_pow₀ L.large_P.one_le three_ne_zero).trans L.wide
  refine le_trans ?_ (L.large_w.mul_log_pow_le C (4 * n))
  rw [pow_mul]; gcongr

theorem mild_ℓ : L.Mild L.ℓ := ⟨L.ℓ_pos, L.mild⟩
theorem slight_inv : L.Slight L.P⁻¹ := ⟨inv_pos.2 L.P_pos, 1, by simp [L.P_pos.ne']⟩

variable {L}

theorem Mild.mono (h : L.Mild b) (pos : 0 < a) (le : a ≤ b) : L.Mild a :=
  ⟨pos, fun n => (pow_le_pow_left₀ pos.le le n).trans (h.pow_le n)⟩

theorem Mild.pow (h : L.Mild a) (k : ℕ) : L.Mild (a ^ k) := ⟨pow_pos h.pos k, fun n => pow_mul a k n ▸ h.pow_le _⟩

theorem Mild.mul (h : L.Mild a) (k : L.Mild b) : L.Mild (a * b) := by
  have := h.pos; have := k.pos
  rcases le_total a b with le | le
  · exact (k.pow 2).mono (by positivity) (by nlinarith)
  · exact (h.pow 2).mono (by positivity) (by nlinarith)

theorem Mild.of_le (n : ℕ) (pos : 0 < a) (le : a ≤ n) : L.Mild a := L.mild_ℓ.mono pos (le.trans (L.large n))

theorem Mild.ofNat (n : ℕ) [n.AtLeastTwo] : L.Mild (ofNat(n) : I.K) := .of_le n Nat.ofNat_pos le_rfl

theorem Mild.add (h : L.Mild a) (k : L.Mild b) : L.Mild (a + b) := by
  rcases le_total a b with le | le
  · exact ((Mild.ofNat 2).mul k).mono (add_pos h.pos k.pos) (by linarith)
  · exact ((Mild.ofNat 2).mul h).mono (add_pos h.pos k.pos) (by linarith)

theorem mild_log : L.Mild L.P.log := ⟨L.large_P.log.pos, fun n => by simpa using L.large_P.mul_log_pow_le 1 n⟩

theorem Slight.mono (h : L.Slight b) (pos : 0 < a) (le : a ≤ b) : L.Slight a :=
  ⟨pos, h.pow_le.imp fun n k => le_trans (by have := L.P_pos; gcongr) k⟩

theorem Slight.lt_one (h : L.Slight a) : a < 1 := by
  obtain ⟨n, k⟩ := h.pow_le
  by_contra! le
  nlinarith [one_le_pow₀ (n := n) le, L.large_P.ofNat_le 2]

theorem Slight.mild (h : L.Slight a) : L.Mild a := .of_le 1 h.pos (by simpa using h.lt_one.le)

theorem Mild.mul_slight (h : L.Mild a) (k : L.Slight b) : L.Slight (a * b) := by
  obtain ⟨n, le⟩ := k.pow_le
  have := k.pos; have := L.P_pos
  refine ⟨mul_pos h.pos k.pos, 2 * n, ?_⟩
  calc _ ≤ L.P * b ^ (2 * n) * L.P := by rw [mul_pow]; gcongr; exact h.pow_le _
    _ = (b ^ n * L.P) ^ 2 := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) le

theorem Slight.of_pow {n : ℕ} (h : L.Slight (a ^ n)) (pos : 0 < a) : L.Slight a :=
  let ⟨k, le⟩ := h.pow_le; ⟨pos, n * k, by rwa [pow_mul]⟩

theorem Slight.pow (h : L.Slight a) {n : ℕ} (hn : n ≠ 0) : L.Slight (a ^ n) :=
  h.mono (pow_pos h.pos n) (pow_le_of_le_one h.pos.le h.lt_one.le hn)

theorem Slight.add (h : L.Slight a) (k : L.Slight b) : L.Slight (a + b) := by
  rcases le_total a b with le | le
  · exact ((Mild.ofNat 2).mul_slight k).mono (add_pos h.pos k.pos) (by linarith)
  · exact ((Mild.ofNat 2).mul_slight h).mono (add_pos h.pos k.pos) (by linarith)

theorem Slight.lt_inv (h : L.Slight a) (k : L.Mild b) : a < b⁻¹ := by
  rw [← one_div, lt_div_iff₀' k.pos]; exact (k.mul_slight h).lt_one

theorem Slight.large_inv (h : L.Slight a) : a⁻¹.Large :=
  L.large_ℓ.mono (le_inv_of_le_inv₀ h.pos (h.lt_inv L.mild_ℓ).le)

theorem slight_logU_div : L.Slight (I.logU / L.P) := by
  have := L.P_pos
  refine ⟨div_pos I.large_logU.pos this, 11, ?_⟩
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity), pow_succ L.P]
  gcongr; exact L.logU_le

end FiniteCoverTheory.DivisibilityMarkings.MarkedPrimeParameters
