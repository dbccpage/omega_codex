import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset

structure Magnitudes {k : ℕ} (K : Fin k → ℕ+) where
  var : Fin k → ℝ
  le_var : ∀ i, (K i : ℝ) ≤ var i

namespace Magnitudes

variable {k : ℕ} {K : Fin k → ℕ+} (𝓜 : Magnitudes K)

@[ext] structure Monomial (k : ℕ) where
  coeff : ℚ
  exponent : Fin k → ℤ

namespace Monomial

variable (m m' : Monomial k)

instance instDecidableEq : Decidable (m = m') := decidable_of_iff' _ Monomial.ext_iff

def mul : Monomial k := ⟨m.coeff * m'.coeff, m.exponent + m'.exponent⟩

def zpow (n : ℤ) : Monomial k := ⟨m.coeff ^ n, fun i => m.exponent i * n⟩

def coeffAt (K : Fin k → ℕ+) (v : Fin k → ℤ) : ℚ :=
  m.coeff * ∏ i, (K i : ℚ) ^ max (m.exponent i - v i) (-99)

def addBound (K : Fin k → ℕ+) : Monomial k :=
  let v := m.exponent ⊔ m'.exponent
  ⟨m.coeffAt K v + m'.coeffAt K v, v⟩

end Monomial

noncomputable def eval (m : Monomial k) : ℝ := m.coeff * ∏ i, 𝓜.var i ^ m.exponent i

variable {m m' : Monomial k} {x y : ℝ}

theorem var_pos (i : Fin k) : 0 < 𝓜.var i := (Nat.cast_pos.2 (K i).pos).trans_le (𝓜.le_var i)

theorem prod_pos (v : Fin k → ℤ) : 0 < ∏ i, 𝓜.var i ^ v i :=
  Finset.prod_pos fun i _ => zpow_pos (𝓜.var_pos i) _

theorem eval_mul : 𝓜.eval (m.mul m') = 𝓜.eval m * 𝓜.eval m' := by
  simp only [eval, Monomial.mul, Pi.add_apply, zpow_add₀ (𝓜.var_pos _).ne', prod_mul_distrib,
    Rat.cast_mul]
  ring

theorem eval_zpow (n : ℤ) : 𝓜.eval (m.zpow n) = 𝓜.eval m ^ n := by
  simp only [eval, Monomial.zpow, zpow_mul, prod_zpow, Rat.cast_zpow, mul_zpow]

theorem eval_le_eval_coeffAt (nonneg : 0 ≤ 𝓜.eval m) {v : Fin k → ℤ} (le : m.exponent ≤ v) :
    𝓜.eval m ≤ 𝓜.eval ⟨m.coeffAt K v, v⟩ := by
  let gain (i : Fin k) : ℝ := (K i : ℝ) ^ max (m.exponent i - v i) (-99)
  have factor_le (i : Fin k) : 𝓜.var i ^ m.exponent i ≤ gain i * 𝓜.var i ^ v i := by
    rw [← div_le_iff₀ (zpow_pos (𝓜.var_pos i) _), ← zpow_sub₀ (𝓜.var_pos i).ne']
    calc 𝓜.var i ^ (m.exponent i - v i) ≤ (K i : ℝ) ^ (m.exponent i - v i) := by
          rw [← neg_sub, zpow_neg, zpow_neg]
          exact inv_anti₀ (by positivity)
            (zpow_le_zpow_left₀ (sub_nonneg.2 (le i)) (by positivity) (𝓜.le_var i))
      _ ≤ gain i := zpow_le_zpow_right₀ (mod_cast (K i).pos) (le_max_left ..)
  calc 𝓜.eval m ≤ m.coeff * ∏ i, gain i * 𝓜.var i ^ v i := by
        refine mul_le_mul_of_nonneg_left ?_ (nonneg_of_mul_nonneg_left nonneg (𝓜.prod_pos _))
        exact prod_le_prod₀ (fun i _ => (zpow_pos (𝓜.var_pos i) _).le) fun i _ => factor_le i
    _ = 𝓜.eval ⟨m.coeffAt K v, v⟩ := by
        simp [eval, Monomial.coeffAt, gain, prod_mul_distrib, mul_assoc]

class IsMonomial (x : ℝ) (m : outParam (Monomial k)) : Prop where
  eq_eval : x = 𝓜.eval m

class IsBoundedBy (x : ℝ) (m : outParam (Monomial k)) : Prop where
  abs_le : |x| ≤ 𝓜.eval m

section IsMonomial

instance : 𝓜.IsMonomial 1 ⟨1, 0⟩ := ⟨by simp [eval]⟩

instance (n : ℕ) [n.AtLeastTwo] : 𝓜.IsMonomial ofNat(n) ⟨n, 0⟩ := ⟨by simp [eval]; rfl⟩

variable [hx : 𝓜.IsMonomial x m] [hy : 𝓜.IsMonomial y m']

instance : 𝓜.IsMonomial (x * y) (m.mul m') := ⟨by rw [eval_mul, hx.eq_eval, hy.eq_eval]⟩

instance : 𝓜.IsMonomial x⁻¹ (m.zpow (-1)) := ⟨by rw [eval_zpow, hx.eq_eval, zpow_neg_one]⟩

instance : 𝓜.IsMonomial (x / y) (m.mul (m'.zpow (-1))) := div_eq_mul_inv x y ▸ inferInstance

instance (n : ℕ) : 𝓜.IsMonomial (x ^ n) (m.zpow n) := ⟨by rw [eval_zpow, hx.eq_eval, zpow_natCast]⟩

instance (priority := low) : 𝓜.IsBoundedBy x ⟨|m.coeff|, m.exponent⟩ :=
  ⟨by simp only [hx.eq_eval, eval, abs_mul, abs_of_pos (𝓜.prod_pos _), Rat.cast_abs, le_rfl]⟩

end IsMonomial

theorem pos_of_isMonomial [hx : 𝓜.IsMonomial x m]
    (coeff_pos : 0 < m.coeff := by decide +kernel) : 0 < x :=
  hx.eq_eval ▸ mul_pos (mod_cast coeff_pos) (𝓜.prod_pos _)

theorem isMonomial (x : ℝ) [hx : 𝓜.IsMonomial x m] (expands : m = m' := by decide +kernel) :
    𝓜.IsMonomial x m' :=
  expands ▸ hx

theorem isMonomial_var (i : Fin k) : 𝓜.IsMonomial (𝓜.var i) ⟨1, Pi.single i 1⟩ :=
  ⟨by simp [eval, Pi.single_apply]⟩

theorem isMonomial_of_var_eq (i : Fin k) (x : ℝ) [hx : 𝓜.IsMonomial x m]
    (eq : 𝓜.var i = y / x := by rfl)
    (expands : m.mul ⟨1, Pi.single i 1⟩ = m' := by decide +kernel) : 𝓜.IsMonomial y m' := by
  have ne : x ≠ 0 := (div_ne_zero_iff.1 (eq ▸ (𝓜.var_pos i).ne')).2
  constructor
  rw [← expands, eval_mul, ← hx.eq_eval, ← (𝓜.isMonomial_var i).eq_eval, eq, mul_div_cancel₀ _ ne]

section IsBounded

variable [hx : 𝓜.IsBoundedBy x m]

theorem eval_nonneg (x : ℝ) [hx : 𝓜.IsBoundedBy x m] : 0 ≤ 𝓜.eval m :=
  (abs_nonneg x).trans hx.abs_le

instance : 𝓜.IsBoundedBy |x| m := ⟨(abs_abs x).trans_le hx.abs_le⟩

instance (n : ℕ) : 𝓜.IsBoundedBy (x ^ n) (m.zpow n) :=
  ⟨by grw [abs_pow, hx.abs_le, eval_zpow, zpow_natCast]⟩

instance [hy : 𝓜.IsBoundedBy y m'] : 𝓜.IsBoundedBy (x * y) (m.mul m') :=
  ⟨by
    rw [abs_mul, eval_mul]
    exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg y) (𝓜.eval_nonneg x)⟩

instance [𝓜.IsBoundedBy y⁻¹ m'] :
    𝓜.IsBoundedBy (x / y) (m.mul m') := div_eq_mul_inv x y ▸ inferInstance

instance [hy : 𝓜.IsBoundedBy y m'] : 𝓜.IsBoundedBy (x + y) (m.addBound m' K) :=
  ⟨by
    grw [abs_add_le, hx.abs_le, hy.abs_le,
      𝓜.eval_le_eval_coeffAt (𝓜.eval_nonneg x) (le_sup_left (b := m'.exponent)),
      𝓜.eval_le_eval_coeffAt (𝓜.eval_nonneg y) (le_sup_right (a := m.exponent))]
    simp [eval, Monomial.addBound, add_mul]⟩

theorem boundedBy_of_nonneg_of_le (le : y ≤ x)
    (nonneg : 0 ≤ y := by positivity) : 𝓜.IsBoundedBy y m :=
  ⟨((abs_of_nonneg nonneg).trans_le le).trans ((le_abs_self x).trans hx.abs_le)⟩

theorem le_monomial [hy : 𝓜.IsMonomial y m']
    (le : (∀ i, m.exponent i ≤ m'.exponent i) ∧ m.coeffAt K m'.exponent ≤ m'.coeff :=
      by decide +kernel) : x ≤ y := by
  grw [le_abs_self x, hx.abs_le, 𝓜.eval_le_eval_coeffAt (𝓜.eval_nonneg x) le.1, hy.eq_eval]
  exact mul_le_mul_of_nonneg_right (mod_cast le.2) (𝓜.prod_pos _).le

end IsBounded

end Magnitudes
