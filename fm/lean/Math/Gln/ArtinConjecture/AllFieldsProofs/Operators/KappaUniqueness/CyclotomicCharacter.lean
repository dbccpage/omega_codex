import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Function Topology Filter
namespace KappaUniqueness
open ArtinAllFields.EF.Op ArtinSoluble.L

variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem norm_quot {y : ℚ_[p]} (hy : y ≠ 0) : ‖y / (p : ℚ_[p]) ^ y.valuation‖ = 1 := by
  have h0 : ((p : ℚ_[p]) ^ y.valuation) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.1.ne_zero)
  rw [norm_div, Padic.norm_eq_zpow_neg_valuation hy, norm_zpow, Padic.norm_p, inv_zpow', div_self]
  exact zpow_ne_zero _ (by have := hp.1.pos; positivity)

theorem coe_cyc {x : K} (hx : x ≠ 0) :
    ((cyc x : ℤ_[p]) : ℚ_[p]) = Algebra.norm ℚ_[p] x / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x).valuation := by
  have hN : Algebra.norm ℚ_[p] x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  exact Function.invFun_eq (f := fun z : ℤ_[p] => (z : ℚ_[p])) ⟨⟨_, (norm_quot hN).le⟩, rfl⟩

theorem cyc_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : cyc (x * y) = cyc x * cyc y := by
  have hNx : Algebra.norm ℚ_[p] x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have hNy : Algebra.norm ℚ_[p] y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  apply Subtype.ext
  rw [PadicInt.coe_mul, coe_cyc (mul_ne_zero hx hy), coe_cyc hx, coe_cyc hy, map_mul, Padic.valuation_mul hNx hNy,
    zpow_add₀ (by exact_mod_cast hp.1.ne_zero), mul_div_mul_comm]

theorem cyc_one : cyc (1 : K) = 1 := by
  apply Subtype.ext
  rw [coe_cyc (one_ne_zero : (1 : K) ≠ 0)]; simp

theorem cyc_pow {x : K} (hx : x ≠ 0) (n : ℕ) : cyc (x ^ n) = cyc x ^ n := by
  induction n with
  | zero => simpa using cyc_one
  | succ n ih => rw [pow_succ, cyc_mul (pow_ne_zero _ hx) hx, ih, pow_succ]

omit [FiniteDimensional ℚ_[p] K] in
theorem continuous_norm_alg : Continuous fun x : K => Algebra.norm ℚ_[p] x := by
  have : (fun x : K => Algebra.norm ℚ_[p] x) = fun x => (ContinuousLinearMap.mul ℚ_[p] K x).det := by
    funext x; rfl
  rw [this]
  exact ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul ℚ_[p] K).continuous

theorem cyc_near (e : ℕ) : ∀ᶠ x in 𝓝 (1 : K), (p : ℤ_[p]) ^ e ∣ cyc x - 1 := by
  rcases e with _ | e
  · exact .of_forall fun _ => by simp
  have c := continuous_norm_alg (K := K) |>.tendsto 1
  rw [map_one] at c
  have lt : (0 : ℝ) < (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) := zpow_pos (by exact_mod_cast hp.1.pos) _
  filter_upwards [c.eventually (Metric.closedBall_mem_nhds (1 : ℚ_[p]) lt), eventually_ne_nhds (one_ne_zero (α := K))] with x hx x0
  rw [dist_eq_norm] at hx
  have lt1 : (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by exact_mod_cast hp.1.one_lt) (by omega)
  have hN : Algebra.norm ℚ_[p] x ≠ 0 := (Algebra.norm_ne_zero_iff).2 x0
  have n1 : ‖Algebra.norm ℚ_[p] x‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := Algebra.norm ℚ_[p] x - 1) (y := 1)
      (by rw [norm_one]; exact (hx.trans_lt lt1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (hx.trans lt1.le)] at h
  have hv : (Algebra.norm ℚ_[p] x).valuation = 0 := by
    have h := Padic.norm_eq_zpow_neg_valuation hN
    rw [n1] at h
    have h2 : (p : ℝ) ^ (-(Algebra.norm ℚ_[p] x).valuation) = (p : ℝ) ^ (0 : ℤ) := by rw [← h, zpow_zero]
    have := zpow_right_injective₀ (a := (p : ℝ)) (by exact_mod_cast hp.1.pos) (by exact_mod_cast hp.1.ne_one) h2
    omega
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, coe_cyc x0, hv, zpow_zero, div_one]
  exact hx

end KappaUniqueness
