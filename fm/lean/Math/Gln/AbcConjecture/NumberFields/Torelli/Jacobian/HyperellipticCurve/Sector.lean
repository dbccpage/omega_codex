import Mathlib

noncomputable section

namespace AbcNumberFields.Torelli.Abel.Sector

open Complex Set

def sector (k : ℕ) : Set ℂ := {u | u ∈ slitPlane ∧ |arg u| < Real.pi / k}

theorem isOpen_sector (k : ℕ) : IsOpen (sector k) := by
  have hc : ContinuousOn (fun u : ℂ => |arg u|) slitPlane :=
    fun u hu => (continuousAt_arg hu).abs.continuousWithinAt
  exact hc.isOpen_inter_preimage isOpen_slitPlane isOpen_Iio

private theorem log_pow_of_mem {k : ℕ} (hk : k ≠ 0) {u : ℂ} (hu : u ∈ sector k) :
    log (u ^ k) = k * log u := by
  have hu0 : u ≠ 0 := slitPlane_ne_zero hu.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have habs := hu.2
  rw [abs_lt] at habs
  have h1 : -Real.pi < k * arg u := by
    have := (div_lt_iff₀' hk').mp (by rw [neg_div]; exact habs.1 : -(Real.pi) / k < arg u)
    linarith
  have h2 : k * arg u < Real.pi := (lt_div_iff₀' hk').mp habs.2
  rw [← exp_log hu0, ← exp_nat_mul, log_exp, exp_log hu0]
  · simpa [log_im] using h1
  · simpa [log_im] using h2.le

theorem pow_mem_slitPlane {k : ℕ} (hk : k ≠ 0) {u : ℂ} (hu : u ∈ sector k) : u ^ k ∈ slitPlane := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have habs := hu.2
  rw [abs_lt] at habs
  have h2 : k * arg u < Real.pi := (lt_div_iff₀' hk').mp habs.2
  rw [mem_slitPlane_iff_arg]
  refine ⟨?_, pow_ne_zero _ (slitPlane_ne_zero hu.1)⟩
  rw [← log_im, log_pow_of_mem hk hu]
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero, log_im]
  exact h2.ne

theorem root_pow {k : ℕ} (hk : k ≠ 0) {u : ℂ} (hu : u ∈ sector k) : (u ^ k) ^ ((k : ℂ)⁻¹) = u := by
  have hu0 : u ≠ 0 := slitPlane_ne_zero hu.1
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [cpow_def_of_ne_zero (pow_ne_zero _ hu0), log_pow_of_mem hk hu, mul_comm (k : ℂ),
    mul_assoc, mul_inv_cancel₀ hkc, mul_one, exp_log hu0]

theorem pow_root {k : ℕ} (hk : k ≠ 0) (w : ℂ) : (w ^ ((k : ℂ)⁻¹)) ^ k = w :=
  cpow_nat_inv_pow w hk

theorem root_mem_sector {k : ℕ} (hk : k ≠ 0) {w : ℂ} (hw : w ∈ slitPlane) :
    w ^ ((k : ℂ)⁻¹) ∈ sector k := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ha := neg_pi_lt_arg w
  have hb : arg w < Real.pi := lt_of_le_of_ne (arg_le_pi w) (slitPlane_arg_ne_pi hw)
  have him : (log w * (k : ℂ)⁻¹).im = arg w / k := by
    rw [← ofReal_natCast, ← ofReal_inv, mul_comm, im_ofReal_mul, log_im]; ring
  have hpi := Real.pi_pos
  have hdiv1 : -Real.pi / k < arg w / k := div_lt_div_of_pos_right ha hk0
  have hdiv2 : arg w / k < Real.pi / k := div_lt_div_of_pos_right hb hk0
  have hle : Real.pi / k ≤ Real.pi := div_le_self hpi.le hk'
  have hargr : arg (w ^ ((k : ℂ)⁻¹)) = arg w / k := by
    rw [cpow_def_of_ne_zero hw0, ← log_im, log_exp] <;> rw [him]
    · rw [neg_div] at hdiv1; linarith
    · linarith
  refine ⟨?_, ?_⟩
  · rw [mem_slitPlane_iff_arg, hargr]
    refine ⟨by linarith, ?_⟩
    rw [cpow_def_of_ne_zero hw0]; exact exp_ne_zero _
  · rw [hargr, abs_lt]; rw [neg_div] at hdiv1; exact ⟨hdiv1, hdiv2⟩

end AbcNumberFields.Torelli.Abel.Sector
