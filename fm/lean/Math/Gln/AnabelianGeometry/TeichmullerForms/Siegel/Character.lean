import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel

def e (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

theorem e_add (z w : ℂ) : e (z + w) = e z * e w := by simp [e, mul_add, Complex.exp_add]

@[simp] theorem e_intCast (k : ℤ) : e k = 1 := by
  rw [e, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

def awayInt (p : ℕ) : Subring ℚ where
  carrier := {r | ∃ (j : ℕ) (k : ℤ), (p : ℚ) ^ j * r = k}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro r s ⟨i, k, h⟩ ⟨j, l, h'⟩
    exact ⟨i + j, p ^ j * k + p ^ i * l, by push_cast; rw [← h, ← h']; ring⟩
  mul_mem' := by
    rintro r s ⟨i, k, h⟩ ⟨j, l, h'⟩
    exact ⟨i + j, k * l, by push_cast; rw [← h, ← h']; ring⟩
  neg_mem' := by
    rintro r ⟨i, k, h⟩
    exact ⟨i, -k, by push_cast; rw [← h]; ring⟩

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_int_of_norm_le_one {r : ℚ} (hr : r ∈ awayInt p) (h : ‖(r : ℚ_[p])‖ ≤ 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨j, k, hk⟩ := hr
  have hk' : (k : ℚ_[p]) = (p : ℚ_[p]) ^ j * r := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) hk.symm
  obtain ⟨l, rfl⟩ : (p : ℤ) ^ j ∣ k := by
    rw [← Padic.norm_int_le_pow_iff_dvd, hk', norm_mul, Padic.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) h
  exact ⟨l, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hp.out.ne_zero)) (by simpa using hk)⟩

theorem exists_awayInt_near (x : ℚ_[p]) : ∃ r ∈ awayInt p, ‖x - r‖ ≤ 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have h0' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖x‖ h1
  let z : ℤ_[p] := ⟨p ^ j * x, by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    exact inv_mul_le_one_of_le₀ hj.le (by positivity)⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec j z)
  refine ⟨z.appr j / p ^ j, ⟨j, z.appr j, by push_cast; field_simp⟩, ?_⟩
  have : (p : ℚ_[p]) ^ j * x - z.appr j = p ^ j * w := by
    simpa using congrArg ((↑) : ℤ_[p] → ℚ_[p]) hw
  have hx : x - ((z.appr j / p ^ j : ℚ) : ℚ_[p]) = w := by
    push_cast; field_simp; linear_combination this
  rw [hx]
  exact w.2

def fract (x : ℚ_[p]) : ℚ := Int.fract (exists_awayInt_near x).choose

theorem fract_mem (x : ℚ_[p]) : fract x ∈ awayInt p :=
  sub_mem (exists_awayInt_near x).choose_spec.1 (intCast_mem _ _)

theorem norm_sub_fract (x : ℚ_[p]) : ‖x - fract x‖ ≤ 1 := by
  rw [fract, Int.fract, Rat.cast_sub, ← sub_add, Rat.cast_intCast]
  exact (Padic.nonarchimedean _ _).trans
    (max_le (exists_awayInt_near x).choose_spec.2 (Padic.norm_int_le_one _))

theorem fract_eq {x : ℚ_[p]} {r : ℚ} (hr : r ∈ awayInt p) (h : ‖x - r‖ ≤ 1) :
    fract x = Int.fract r := by
  refine Int.fract_eq_fract.2
    (exists_int_of_norm_le_one (sub_mem (exists_awayInt_near x).choose_spec.1 hr) ?_)
  rw [Rat.cast_sub, ← sub_add_sub_cancel _ x]
  exact (Padic.nonarchimedean _ _).trans
    (max_le (by rw [norm_sub_rev]; exact (exists_awayInt_near x).choose_spec.2) h)

theorem e_fract {x : ℚ_[p]} {r : ℚ} (hr : r ∈ awayInt p) (h : ‖x - r‖ ≤ 1) : e (fract x) = e r := by
  rw [fract_eq hr h, Int.fract, sub_eq_add_neg, ← Int.cast_neg, Rat.cast_add, e_add, Rat.cast_intCast,
    e_intCast, mul_one]

variable (p) in
def stdChar : AddChar ℚ_[p] ℂ where
  toFun x := e (fract x)
  map_zero_eq_one' := by simpa using e_fract (x := (0 : ℚ_[p])) (zero_mem _) (by simp)
  map_add_eq_mul' x y := by
    rw [e_fract (add_mem (fract_mem x) (fract_mem y)), Rat.cast_add, e_add]
    rw [Rat.cast_add, add_sub_add_comm]
    exact (Padic.nonarchimedean _ _).trans (max_le (norm_sub_fract x) (norm_sub_fract y))

theorem stdChar_eq {x : ℚ_[p]} {r : ℚ} (hr : r ∈ awayInt p) (h : ‖x - r‖ ≤ 1) : stdChar p x = e r :=
  e_fract hr h

theorem stdChar_ratCast {r : ℚ} (hr : r ∈ awayInt p) : stdChar p r = e r := stdChar_eq hr (by simp)

end MainClauses.AnabelianReciprocity.Forms.Siegel
