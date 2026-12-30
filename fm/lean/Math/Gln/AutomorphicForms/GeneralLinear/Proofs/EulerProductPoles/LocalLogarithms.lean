import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open Complex Filter Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductExponential
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

theorem negLog_pnat {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ+ => w ^ (j : ℕ) / ((j : ℕ) : ℂ)) (-Complex.log (1 - w)) := by
  have h := Complex.hasSum_taylorSeries_neg_log hw
  refine (Function.Injective.hasSum_iff (f := fun n : ℕ => w ^ n / (n : ℂ)) PNat.coe_injective ?_).2 h
  intro x hx
  have hx0 : x = 0 := by
    by_contra h0
    exact hx ⟨⟨x, Nat.pos_of_ne_zero h0⟩, rfl⟩
  subst hx0; simp

theorem locSum (a : Multiset ℂ) (X : ℂ) (h : ∀ z ∈ a, ‖z * X‖ < 1) :
    HasSum (fun j : ℕ+ => (a.map (· ^ (j : ℕ))).sum * X ^ (j : ℕ) / ((j : ℕ) : ℂ))
      (-(a.map fun z => Complex.log (1 - z * X)).sum) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih =>
    have h1 := negLog_pnat (h z (Multiset.mem_cons_self z a))
    have h2 := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    convert h1.add h2 using 1
    · funext j; simp only [Multiset.map_cons, Multiset.sum_cons, mul_pow]; ring
    · simp only [Multiset.map_cons, Multiset.sum_cons]; ring

theorem locExp (a : Multiset ℂ) (X : ℂ) (h : ∀ z ∈ a, ‖z * X‖ < 1) :
    Complex.exp (-(a.map fun z => Complex.log (1 - z * X)).sum) = (eulerFactorPolynomial a X)⁻¹ := by
  induction a using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons z a ih =>
    have hz : 1 - z * X ≠ 0 := by
      intro h0
      have h3 := h z (Multiset.mem_cons_self z a)
      rw [show z * X = 1 by linear_combination -h0] at h3
      simp at h3
    rw [show eulerFactorPolynomial (z ::ₘ a) X = (1 - z * X) * eulerFactorPolynomial a X by simp [eulerFactorPolynomial]]
    rw [Multiset.map_cons, Multiset.sum_cons, neg_add, Complex.exp_add, Complex.exp_neg,
      Complex.exp_log hz, ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)), mul_inv]

theorem hasProd_cexp {ι : Type*} {f : ι → ℂ} {a : ℂ} (h : HasSum f a) :
    HasProd (fun i => Complex.exp (f i)) (Complex.exp a) :=
  Tendsto.congr (fun s => Complex.exp_sum s f) ((Complex.continuous_exp.tendsto a).comp h)

theorem geo {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) (j : ℕ+) :
    r ^ (j : ℕ) ≤ 2 * r * (1 / 2) ^ (j : ℕ) := by
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by have := j.pos; omega⟩
  rw [hm, pow_succ, pow_succ]
  have : r ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ h0 h1 m
  nlinarith [pow_nonneg h0 m]

theorem cpow_neg_pow_eq_exp {x : ℝ} (hx : 0 < x) (j : ℕ) (s : ℂ) :
    ((x : ℂ) ^ (-s)) ^ j = Complex.exp (-((j : ℂ) * (Real.log x : ℂ)) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.exp_nat_mul,
    ← Complex.ofReal_log hx.le]
  ring_nf

theorem qpow' {x : ℝ} (hx : 0 < x) (j : ℕ) (s : ℂ) :
    ((x ^ j : ℝ) : ℂ) ^ (-s) = Complex.exp (-((j : ℂ) * (Real.log x : ℂ)) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hx j).ne'),
    ← Complex.ofReal_log (pow_pos hx j).le, Real.log_pow]
  push_cast; ring_nf

theorem norm_ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖(x : ℂ) ^ (-s)‖ = x ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

theorem hasDerivAt_term (c a s : ℂ) :
    HasDerivAt (fun s => c * Complex.exp (-a * s)) (-(a * (c * Complex.exp (-a * s)))) s := by
  have h := (((hasDerivAt_id s).const_mul (-a)).cexp).const_mul c
  simp only [id, mul_one] at h
  exact h.congr_deriv (by ring)

end GeneralLinearForms.Proofs₂.EulerProductExponential
