import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeTorusSpectralChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeTorusSpectralChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 41d187e93180fe2f4620a7ec45e51a11f85417f278051db5c11ffaaea0dfdc98
-/

/-!
Checks for PDF pp. 108-125. The zeta expression is related to the actual
printed positive-branch spectral series on its convergence half-plane.
Its derivative at zero retains a nonzero logarithmic term. Identification
of that series with a geometric curl realization, and the special value
of the zeta derivative at -2, are separate written imports.

The circle witness distinguishes invariance under a finite subgroup from
a prescribed continuous weight. The exponential check distinguishes the
even part of a first-order evolution from a heat kernel. The quadratic
check records the normalization needed before a nonzero helicity could
be fixed by orbit type. No knot, manifold or physical mass theorem is
claimed by these statements. Cutoff identities concern the series in (89),
not an identification of that series with a geometric operator. The group,
phase and polynomial checks isolate obstructions to the later arguments.
The muon inequality uses the printed prediction, its rounding interval,
and the cited PDG table as supplied numerical inputs, not measured facts
established by Lean or a theory-error model.
-/
noncomputable section
namespace GaugeTorusSpectralChecks

def positiveCurlZeta (s : ℂ) : ℂ := riemannZeta (s - 2) - riemannZeta s

theorem positiveCurlZeta_series (s : ℂ) (hs : 3 < s.re) :
    positiveCurlZeta s =
      ∑' n : ℕ, (n : ℂ) * ((n : ℂ) + 2) / ((n : ℂ) + 1) ^ s := by
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 2).re := by
    change 1 < s.re - 2
    linarith
  have summable_shift (p : ℂ) (hp : 1 < p.re) :
      Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ p) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hp)
  rw [positiveCurlZeta, zeta_eq_tsum_one_div_nat_add_one_cpow hs2,
    zeta_eq_tsum_one_div_nat_add_one_cpow hs1,
    ← Summable.tsum_sub (summable_shift _ hs2) (summable_shift _ hs1)]
  apply tsum_congr
  intro n
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  rw [Complex.cpow_sub s 2 hn, Complex.cpow_two, one_div_div]
  ring

theorem positiveCurlZeta_derivative :
    HasDerivAt positiveCurlZeta
      (deriv riemannZeta (-2) - deriv riemannZeta 0) 0 := by
  have hz : HasDerivAt riemannZeta (deriv riemannZeta (0 - 2)) (0 - 2) :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have hshift := hz.comp 0 ((hasDerivAt_id (0 : ℂ)).sub_const 2)
  change HasDerivAt (fun s : ℂ => riemannZeta (s - 2) - riemannZeta s) _ _
  convert hshift.sub
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt using 1 <;>
    simp [Function.comp_def]
  rfl

theorem positiveCurl_logdet :
    -deriv positiveCurlZeta 0 =
      -deriv riemannZeta (-2) - Complex.log (2 * (Real.pi : ℂ)) / 2 := by
  rw [positiveCurlZeta_derivative.deriv, deriv_riemannZeta_zero]
  ring

theorem positiveCurl_logdet_not_truncated :
    -deriv positiveCurlZeta 0 ≠ -deriv riemannZeta (-2) := by
  have hpos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlog : Complex.log (2 * (Real.pi : ℂ)) ≠ 0 := by
    have hr : (Real.log (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    simpa only [Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi),
      Complex.ofReal_mul, Complex.ofReal_ofNat] using hr
  rw [positiveCurl_logdet]
  intro h
  have hz : Complex.log (2 * (Real.pi : ℂ)) / 2 = 0 := sub_eq_self.mp h
  exact hlog ((div_eq_zero_iff).mp hz |>.resolve_right (by norm_num))

theorem even_evolution_ne_heat (t a : ℝ) (ht : 0 < t) (ha : a ≠ 0) :
    (Real.exp (t * a) + Real.exp (-(t * a))) / 2 ≠
      Real.exp (-t * a ^ 2) := by
  have heven : 1 ≤ (Real.exp (t * a) + Real.exp (-(t * a))) / 2 := by
    simpa only [Real.cosh_eq] using Real.one_le_cosh (t * a)
  have hheat : Real.exp (-t * a ^ 2) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (sq_pos_of_ne_zero ha)
  linarith

theorem cyclic_invariance_does_not_select_weight :
    ∃ f : Circle → ℂ, f 1 = 1 ∧
      (∀ z w : Circle, z ^ 2 = 1 → f (z * w) = f w) ∧
      ¬ (∀ z w : Circle, f (z * w) = (z : ℂ) ^ 2 * f w) := by
  refine ⟨fun _ => 1, rfl, by simp, ?_⟩
  intro h
  have hz := h (Circle.exp (Real.pi / 2)) 1
  have he : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    simp [Circle.coe_exp, Complex.ofReal_div, Complex.exp_pi_div_two_mul_I]
  rw [he] at hz
  norm_num [Complex.I_sq] at hz

theorem quadratic_not_amplitude_invariant
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (v : V) (hv : q v ≠ 0) :
    q ((2 : ℝ) • v) ≠ q v := by
  rw [q.map_smul]
  simp only [smul_eq_mul]
  intro h
  apply hv
  linarith

theorem quadratic_radial_derivative
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (v : V) :
    HasDerivAt (fun t : ℝ => q ((1 + t) • v)) (2 * q v) 0 := by
  have h := (((hasDerivAt_const (0 : ℝ) 1).add (hasDerivAt_id 0)).pow 2).mul_const (q v)
  convert h using 1
  · ext t
    rw [q.map_smul]
    simp only [smul_eq_mul, pow_two]
    rfl
  · norm_num

/-- The summand of the positive curl series, with the harmless zero term j=0. -/
def curlTerm (j : ℕ) (s : ℂ) : ℂ :=
  (j : ℂ) * ((j : ℂ) + 2) / ((j : ℂ) + 1) ^ s

theorem curlTerm_summable (s : ℂ) (hs : 3 < s.re) :
    Summable (fun j => curlTerm j s) := by
  have hsum (p : ℂ) (hp : 1 < p.re) :
      Summable (fun j : ℕ => 1 / ((j : ℂ) + 1) ^ p) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hp)
  have hs2 : 1 < (s - 2).re := by
    change 1 < s.re - 2
    linarith
  apply ((hsum (s - 2) hs2).sub (hsum s (by linarith))).congr
  intro j
  have hj : (j : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (j : ℝ) + 1 ≠ 0 by positivity)
  dsimp [curlTerm]
  rw [Complex.cpow_sub s 2 hj, Complex.cpow_two, one_div_div]
  ring

/-- The actual cutoff series printed in equation (89), continued by removing
its finite initial segment from the existing zeta difference. This definition
does not identify the cutoff with a fixed weight or a lens-space spectrum. -/
def cutoffCurlZeta (n : ℕ) (s : ℂ) : ℂ :=
  positiveCurlZeta s - ∑ j ∈ Finset.range n, curlTerm j s

theorem cutoffCurlZeta_series (n : ℕ) (s : ℂ) (hs : 3 < s.re) :
    cutoffCurlZeta n s = ∑' j : ℕ, curlTerm (j + n) s := by
  have h := (curlTerm_summable s hs).sum_add_tsum_nat_add n
  rw [cutoffCurlZeta, positiveCurlZeta_series s hs]
  change (∑' j, curlTerm j s) - ∑ j ∈ Finset.range n, curlTerm j s = _
  rw [← h]
  ring

theorem curlTerm_derivative (j : ℕ) :
    HasDerivAt (curlTerm j)
      (-((j : ℂ) * ((j : ℂ) + 2) * Complex.log ((j : ℂ) + 1))) 0 := by
  have hj : (j : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (j : ℝ) + 1 ≠ 0 by positivity)
  have hp := (hasDerivAt_id (0 : ℂ)).const_cpow (c := (j : ℂ) + 1) (Or.inl hj)
  have h := (hasDerivAt_const (0 : ℂ) ((j : ℂ) * ((j : ℂ) + 2))).div hp (by simp)
  convert h using 1
  · rfl
  · simp

theorem cutoffCurlZeta_derivative (n : ℕ) :
    HasDerivAt (cutoffCurlZeta n)
      (deriv positiveCurlZeta 0 +
        ∑ j ∈ Finset.range n, (j : ℂ) * ((j : ℂ) + 2) * Complex.log ((j : ℂ) + 1)) 0 := by
  have h := positiveCurlZeta_derivative.sub
    (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.range n) => curlTerm_derivative j))
  convert h using 1
  · rfl
  · simp [positiveCurlZeta_derivative.deriv, Finset.sum_neg_distrib]

theorem cutoff_logdet_successor (n : ℕ) :
    -deriv (cutoffCurlZeta (n + 1)) 0 = -deriv (cutoffCurlZeta n) 0 -
      (n : ℂ) * ((n : ℂ) + 2) * Complex.log ((n : ℂ) + 1) := by
  rw [(cutoffCurlZeta_derivative (n + 1)).deriv,
    (cutoffCurlZeta_derivative n).deriv, Finset.sum_range_succ]
  ring

theorem cutoff_logdet_two :
    -deriv (cutoffCurlZeta 2) 0 + deriv (cutoffCurlZeta 1) 0 =
      -3 * Complex.log 2 := by
  rw [(cutoffCurlZeta_derivative 2).deriv, (cutoffCurlZeta_derivative 1).deriv]
  norm_num [Finset.sum_range_succ]

theorem cutoff_logdet_three :
    -deriv (cutoffCurlZeta 3) 0 + deriv (cutoffCurlZeta 1) 0 =
      -3 * Complex.log 2 - 8 * Complex.log 3 := by
  rw [(cutoffCurlZeta_derivative 3).deriv, (cutoffCurlZeta_derivative 1).deriv]
  norm_num [Finset.sum_range_succ]
  ring

theorem cutoff_determinant_ratio_two :
    Complex.exp (-deriv (cutoffCurlZeta 2) 0 + deriv (cutoffCurlZeta 1) 0) =
      (1 / 8 : ℂ) := by
  rw [cutoff_logdet_two]
  have h : -3 * Complex.log (2 : ℂ) = -(3 * Complex.log 2) := by ring
  rw [h, Complex.exp_neg]
  have he := Complex.exp_nat_mul (Complex.log 2) 3
  norm_num at he
  rw [he]
  rw [Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
  norm_num

theorem cutoff_determinant_ratio_three :
    Complex.exp (-deriv (cutoffCurlZeta 3) 0 + deriv (cutoffCurlZeta 1) 0) =
      (1 / 52488 : ℂ) := by
  rw [cutoff_logdet_three]
  have h : -3 * Complex.log (2 : ℂ) - 8 * Complex.log 3 =
      -(3 * Complex.log 2) + -(8 * Complex.log 3) := by ring
  rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  have h2 := Complex.exp_nat_mul (Complex.log 2) 3
  have h3 := Complex.exp_nat_mul (Complex.log 3) 8
  norm_num at h2 h3
  rw [h2, h3]
  rw [Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0),
    Complex.exp_log (by norm_num : (3 : ℂ) ≠ 0)]
  norm_num

theorem framing_phase_not_positive_dressing (phase strength : ℝ) (hs : 0 < strength) :
    Complex.exp ((phase : ℂ) * Complex.I) ≠ (Real.exp strength : ℂ) := by
  have hm : ‖Complex.exp ((phase : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp]
  intro h
  rw [h] at hm
  have hp : Real.exp strength > 1 := Real.one_lt_exp_iff.mpr hs
  have he : Real.exp strength = 1 := by
    simpa [abs_of_pos (Real.exp_pos strength)] using hm
  linarith

/-- A nonempty subset invariant under every left translation is the whole
group. Apply to S3 identified with SU(2); no proper torus can satisfy it. -/
theorem left_invariant_nonempty_eq_univ {G : Type*} [Group G] (S : Set G)
    (hne : S.Nonempty) (hleft : ∀ g x, x ∈ S → g * x ∈ S) : S = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨y, hy⟩ := hne
  simpa [mul_assoc] using hleft (x * y⁻¹) y hy

/-- At any chosen root of the trefoil's printed quadratic, exactly one other
root remains, not n-1=2 other roots for n=3. -/
theorem trefoil_quadratic_unique_other_root (z : ℂ) (hz : z ^ 2 - z + 1 = 0) :
    ∃! w : ℂ, w ^ 2 - w + 1 = 0 ∧ w ≠ z := by
  have hne : 1 - z ≠ z := by
    intro h
    have he : z = (1 / 2 : ℂ) := by linear_combination -h / 2
    norm_num [he] at hz
  refine ⟨1 - z, ⟨?_, hne⟩, ?_⟩
  · linear_combination hz
  · intro w hw
    have hp : (w - z) * (w - (1 - z)) = 0 := by
      linear_combination hw.1 - hz
    rcases mul_eq_zero.mp hp with h | h
    · exact (hw.2 (sub_eq_zero.mp h)).elim
    · exact sub_eq_zero.mp h

/-- Even the full nearest-0.001 rounding interval of the printed prediction
lies more than 900 reported experimental error units above the 2024 mean.
This does not combine experimental and theoretical uncertainties. -/
theorem printed_muon_outside_reported_error (m : ℝ)
    (hround : |m - (105661 / 1000 : ℝ)| ≤ 1 / 2000) :
    900 * (23 / 10000000 : ℝ) < m - 1056583755 / 10000000 := by
  have hlo := (abs_le.mp hround).1
  linarith

end GaugeTorusSpectralChecks

#print axioms GaugeTorusSpectralChecks.positiveCurlZeta_series
#print axioms GaugeTorusSpectralChecks.positiveCurlZeta_derivative
#print axioms GaugeTorusSpectralChecks.positiveCurl_logdet
#print axioms GaugeTorusSpectralChecks.positiveCurl_logdet_not_truncated
#print axioms GaugeTorusSpectralChecks.even_evolution_ne_heat
#print axioms GaugeTorusSpectralChecks.cyclic_invariance_does_not_select_weight
#print axioms GaugeTorusSpectralChecks.quadratic_not_amplitude_invariant
#print axioms GaugeTorusSpectralChecks.quadratic_radial_derivative
#print axioms GaugeTorusSpectralChecks.curlTerm_summable
#print axioms GaugeTorusSpectralChecks.cutoffCurlZeta_series
#print axioms GaugeTorusSpectralChecks.curlTerm_derivative
#print axioms GaugeTorusSpectralChecks.cutoffCurlZeta_derivative
#print axioms GaugeTorusSpectralChecks.cutoff_logdet_successor
#print axioms GaugeTorusSpectralChecks.cutoff_logdet_two
#print axioms GaugeTorusSpectralChecks.cutoff_logdet_three
#print axioms GaugeTorusSpectralChecks.cutoff_determinant_ratio_two
#print axioms GaugeTorusSpectralChecks.cutoff_determinant_ratio_three
#print axioms GaugeTorusSpectralChecks.framing_phase_not_positive_dressing
#print axioms GaugeTorusSpectralChecks.left_invariant_nonempty_eq_univ
#print axioms GaugeTorusSpectralChecks.trefoil_quadratic_unique_other_root
#print axioms GaugeTorusSpectralChecks.printed_muon_outside_reported_error
