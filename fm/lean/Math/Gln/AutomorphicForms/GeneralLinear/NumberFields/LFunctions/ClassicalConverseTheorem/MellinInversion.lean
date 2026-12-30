import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.CompleteLFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.CharacterCombinations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LaplaceTransformBound
import Mathlib.Analysis.MellinInversion

open NumberField Filter Complex CongruenceSubgroup MeasureTheory Topology Asymptotics
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Rapid IsSmooth along)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Invert
open GeneralLinearForms.Arcs.VerticalLineIntegral (strip shift integrable_vertical_line)
variable {Λ : ℂ → ℂ} {ε : ℂ}

lemma norm_gam {w : ℂ} (h : 0 < w.re) : ‖Gammaℝ w‖ ≤ π ^ (-w.re / 2) * Real.Gamma (w.re / 2) := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re, Complex.Gamma_eq_integral (by rw [div_ofNat_re]; linarith),
    Real.Gamma_eq_integral (by linarith)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_)
  simp only [norm_mul, norm_real, norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.exp_pos _).le, sub_re, div_ofNat_re, one_re]

lemma gam {m : ℂ} (hm : 0 ≤ m.re) (a : ℂ) : ∃ C, ∀ s : ℂ, s.re = 3 → ‖(s + a) * Gammaℝ (s + m)‖ ≤ C := by
  refine ⟨(1 + ‖a - m‖) * (‖(2 * π : ℂ)‖ * (π ^ (-(3 + m.re + 2) / 2) * Real.Gamma ((3 + m.re + 2) / 2))), fun s hs => ?_⟩
  have n : 1 ≤ ‖s + m‖ := le_trans (by rw [add_re]; linarith) (re_le_norm _)
  have g := norm_gam (w := s + m + 2) (by simp; linarith)
  rw [show (s + m + 2).re = 3 + m.re + 2 by simp [hs]] at g
  have e : (s + m) * Gammaℝ (s + m) = 2 * π * Gammaℝ (s + m + 2) := by
    have := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [Gammaℝ_add_two (norm_pos_iff.1 (by linarith))]; field_simp
  have a1 : ‖s + a‖ ≤ (1 + ‖a - m‖) * ‖s + m‖ := by
    have := norm_add_le (s + m) (a - m)
    rw [show s + m + (a - m) = s + a by ring] at this
    nlinarith [norm_nonneg (a - m)]
  calc _ ≤ (1 + ‖a - m‖) * ‖s + m‖ * ‖Gammaℝ (s + m)‖ := by rw [norm_mul]; gcongr
    _ ≤ _ := by rw [mul_assoc, ← norm_mul, e, norm_mul]; gcongr

lemma decay (o : GaussianFoundations.Zeros.LFun.IsEntireOfOrderOne Λ) (hε : ‖ε‖ = 1) (fe : ∀ s, Λ s = ε * conj (Λ (1 - conj s))) {C : ℝ}
    (h : ∀ s : ℂ, s.re = 3 → ‖(s + 4) * (s + -5) * Λ s‖ ≤ C) (s : ℂ) (h1 : -2 ≤ s.re) (h2 : s.re ≤ 3) : ‖Λ s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
  have d := o.1
  obtain ⟨K, hK⟩ := o.2 1 one_pos
  have := strip (J := fun s => (s + 4) * (s + -5) * Λ s) ⟨by fun_prop, fun _ => ⟨20 * |K|, 2, fun s _ => ?_⟩⟩ (by norm_num : (-2 : ℝ) < 3) (fun s hs => ?_) h s h1 h2
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ this
    have a (x : ℝ) (hx : 1 ≤ (s.re + x) ^ 2) : √(1 + s.im ^ 2) ≤ ‖s + x‖ := by
      rw [norm_eq_sqrt_sq_add_sq]; exact Real.sqrt_le_sqrt (by simpa using hx)
    rw [norm_mul, norm_mul, ← Real.mul_self_sqrt (show 0 ≤ 1 + s.im ^ 2 by positivity)]
    gcongr
    · exact_mod_cast a 4 (by nlinarith)
    · exact_mod_cast a (-5) (by nlinarith)
  · have e := Real.add_one_le_exp ‖s‖
    have n := norm_nonneg s
    have a : ‖s + 4‖ ≤ 4 * Real.exp ‖s‖ := (norm_add_le _ _).trans (by simp; linarith)
    have b : ‖s + -5‖ ≤ 5 * Real.exp ‖s‖ := (norm_add_le _ _).trans (by simp; linarith)
    have c : ‖Λ s‖ ≤ |K| * Real.exp (‖s‖ ^ 2 + 1) := (hK s).trans (by
      rw [one_add_one_eq_two, Real.rpow_two]; gcongr; exacts [le_abs_self K, by linarith])
    rw [Real.rpow_two, show (1 + ‖s‖) ^ 2 = ‖s‖ + ‖s‖ + (‖s‖ ^ 2 + 1) by ring, Real.exp_add, Real.exp_add, norm_mul, norm_mul]
    calc _ ≤ 4 * Real.exp ‖s‖ * (5 * Real.exp ‖s‖) * (|K| * Real.exp (‖s‖ ^ 2 + 1)) := by gcongr
      _ = _ := by ring
  · refine le_of_eq_of_le ?_ (h (1 - conj s) (by simp [hs]; norm_num))
    rw [← norm_conj (_ * Λ (1 - conj s)), ← one_mul ‖conj _‖, ← hε, ← norm_mul, fe s]
    congr 1; simp [map_ofNat]; ring

lemma move (d : Differentiable ℂ Λ) {C : ℝ} (h : ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 → ‖Λ s‖ ≤ C * (1 + s.im ^ 2)⁻¹) (a : ℝ) :
    (Integrable fun t : ℝ => exp (-((3 : ℝ) + t * I - 1 / 2) * a) * Λ ((3 : ℝ) + t * I)) ∧
    ∫ t : ℝ, exp (-((1 / 2 : ℝ) + t * I - 1 / 2) * a) * Λ ((1 / 2 : ℝ) + t * I) = ∫ t : ℝ, exp (-((3 : ℝ) + t * I - 1 / 2) * a) * Λ ((3 : ℝ) + t * I) := by
  have b (s : ℂ) (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 3) : ‖exp (-(s - 1 / 2) * a) * Λ s‖ ≤ Real.exp (3 * |a|) * C * (1 + s.im ^ 2)⁻¹ := by
    rw [norm_mul, mul_assoc]
    gcongr
    · exact Arcs.VerticalLineIntegral.norm_exp_le (by simp [abs_le]; constructor <;> linarith) a
    · exact h s (by linarith) h2
  have D : Differentiable ℂ fun s => exp (-(s - 1 / 2) * a) * Λ s := by fun_prop
  exact ⟨integrable_vertical_line D.continuous fun s hs => b s (by linarith) hs.le, shift D (by norm_num) b⟩

lemma main {Θ : ℝ → ℂ} {r C : ℝ} (hr : 0 < r) (d : Differentiable ℂ Λ) (h : ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 → ‖Λ s‖ ≤ C * (1 + s.im ^ 2)⁻¹)
    (fe : ∀ s, Λ s = ε * conj (Λ (1 - conj s))) (c : ContinuousOn Θ (.Ioi 0)) (m : MellinConvergent Θ (5 / 2 : ℝ))
    (e : ∀ s : ℂ, s.re = 3 → Λ s = r ^ s * (2 * mellin Θ (s - 1 / 2))) {y : ℝ} (hy : 0 < y) : Θ (1 / (r ^ 2 * y)) = ε * conj (Θ y) := by
  have k (t : ℝ) : mellin Θ ((5 / 2 : ℝ) + t * I) = (Real.exp (-Real.log r / 2) / 2 : ℝ) * (exp (-((3 : ℝ) + t * I - 1 / 2) * Real.log r) * Λ ((3 : ℝ) + t * I)) := by
    rw [e _ (by simp), cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'), ← ofReal_log hr.le, ← mul_assoc (exp _), ← exp_add,
      show ((3 : ℝ) + t * I - 1 / 2 : ℂ) = (5 / 2 : ℝ) + t * I by push_cast; ring,
      show -((5 / 2 : ℝ) + t * I) * Real.log r + Real.log r * ((3 : ℝ) + t * I) = -(-Real.log r / 2 : ℂ) by push_cast; ring, exp_neg]
    push_cast; field_simp
  have v : VerticalIntegrable (mellin Θ) (5 / 2 : ℝ) := by
    simp only [VerticalIntegrable, k]; exact (move d h _).1.const_mul _
  have F {y : ℝ} (hy : 0 < y) : Θ y = (1 / (2 * π) * (Real.exp (-Real.log r / 2) / 2) : ℝ) *
      ∫ t : ℝ, exp (-((1 / 2 : ℝ) + t * I - 1 / 2) * (Real.log y + Real.log r : ℝ)) * Λ ((1 / 2 : ℝ) + t * I) := by
    rw [← mellinInv_mellin_eq _ _ hy m v (c.continuousAt (Ioi_mem_nhds hy)), (move d h _).2, mellinInv, real_smul, ofReal_mul, mul_assoc, ← integral_const_mul (↑(Real.exp _ / 2) : ℂ)]
    congr 2; funext t
    rw [k, smul_eq_mul, cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'), ← ofReal_log hy.le, mul_left_comm, ← mul_assoc (exp _), ← exp_add]
    congr 3; push_cast; ring
  rw [F hy, F (by positivity), map_mul, conj_ofReal, mul_left_comm, ← integral_conj, ← integral_const_mul ε]
  congr 2; funext t
  have g := fe ((1 / 2 : ℝ) + t * I)
  rw [show 1 - conj ((1 / 2 : ℝ) + t * I) = (1 / 2 : ℝ) + t * I by simp only [map_mul, map_add, conj_ofReal, conj_I]; push_cast; ring] at g
  rw [map_mul, mul_left_comm, ← g, ← exp_conj, one_div (_ * y), Real.log_inv, Real.log_mul (by positivity) hy.ne', Real.log_pow]
  congr 2
  simp only [map_mul, map_neg, map_sub, map_add, conj_ofReal, conj_I, map_div₀, map_one, map_ofNat]; push_cast; ring

lemma eul_eq {β : Multiset ℂ} (h : β.card ≤ 2) (X : ℂ) : SatakeSystemBackground.eulerFactorPolynomial β X = 1 - β.sum * X + Classes.e2 β * X ^ 2 := by
  obtain h | h | h : β.card = 0 ∨ β.card = 1 ∨ β.card = 2 := by omega
  · simp [Multiset.card_eq_zero.1 h, SatakeSystemBackground.eulerFactorPolynomial, Classes.e2]
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h
    simp [SatakeSystemBackground.eulerFactorPolynomial, Classes.e2]
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h
    simp [SatakeSystemBackground.eulerFactorPolynomial, Classes.e2]; ring

end Invert
open Axis NewformCompleteLFunction Invert
theorem s_invert (h2 : ∀ κ, St_bessel κ) (h23 : ForAllData St_series) : ForAllData St_invert := by
  intro κ D y hy
  have hc := (h23 κ D).1
  obtain ⟨Λ, n, fe, ok⟩ := D.out
  have he : D.e ≤ 1 := by rcases D.parity with h | h <;> omega
  have hk : D.e = 1 → κ.k = 0 := fun h => by rcases D.parity with h | h <;> omega
  have hr := Real.sqrt_pos.2 D.pos
  have hb {n : ℕ} (hn : n ≠ 0) : √(n : ℝ) * D.c n = D.b n := by
    have := sqrt_ne (Nat.pos_of_ne_zero hn)
    simp only [Datum.c, Int.natAbs_natCast, ite_eq_left (Int.natCast_pos.2 (Nat.pos_of_ne_zero hn))]; field_simp
  have S {s : ℂ} (hs : 2 < s.re) : LSeriesSummable D.b s := (LSeriesSummable_congr s hb).1 (lsum hc hs)
  have e (s : ℂ) (hs : s.re = 3) : Λ s = (√D.Q : ℂ) ^ s * (LSeries D.b s * ((κ.shifts D.e 1).map fun m => Gammaℝ (s + m)).prod) := by
    have a := ok.euler s (by linarith)
    simp only [fun p : Nat.Primes => eul_eq (Classes.card_le D p.2), B.LFunctionData.L, invGammaFactor_eq_prod_inv, Multiset.map_zero, Multiset.prod_zero] at a
    have := gam_ne (shifts_re κ D.e) (s := s) (by linarith)
    have : (√D.Q : ℂ) ^ s ≠ 0 := by simp [hr.ne']
    rw [← a.unique (euler (Classes.b_one D) (fun p m hp hm => Classes.b_rec D hp hm) (S (by linarith)))]; field_simp
  obtain ⟨C, hC⟩ : ∃ C, ∀ s : ℂ, s.re = 3 → ‖(s + 4) * (s + -5) * Λ s‖ ≤ C := by
    obtain ⟨m, m', hm⟩ := Multiset.card_eq_two.1 ok.gamma.1
    have q := shifts_re κ D.e
    simp only at hm
    rw [hm] at e q
    obtain ⟨A, hA⟩ := gam (q m (by simp)) 4
    obtain ⟨A', hA'⟩ := gam (q m' (by simp)) (-5)
    refine ⟨√D.Q ^ (3 : ℝ) * (∑' n, ‖LSeries.term D.b 3 n‖) * (|A| * A'), fun s hs => ?_⟩
    have l : ‖LSeries D.b s‖ ≤ ∑' n, ‖LSeries.term D.b 3 n‖ :=
      (norm_tsum_le_tsum_norm (S (by linarith)).norm).trans_eq (by simp [LSeries.norm_term_eq, hs])
    rw [show (s + 4) * (s + -5) * Λ s = (√D.Q : ℂ) ^ s * LSeries D.b s * ((s + 4) * Gammaℝ (s + m) * ((s + -5) * Gammaℝ (s + m'))) by rw [e s hs]; simp; ring,
      norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hr, hs]
    gcongr
    exacts [(hA s hs).trans (le_abs_self A), hA' s hs]
  have c := cont (h2 κ) hc he
  rw [← Real.sq_sqrt D.pos.le]
  refine Invert.main hr ok.order.1 (decay ok.order D.norm fe hC) fe c ?_ (fun s hs => ?_) hy
  · obtain ⟨A, hA⟩ := bound (h2 κ) hc he 0
    refine mellinConvergent_of_isBigO_rpow (a := (3 : ℕ)) (b := 1) (c.locallyIntegrableOn measurableSet_Ioi) ?_ (by norm_num)
      (.of_bound A (eventually_mem_nhdsWithin.mono fun y hy => ?_)) (by norm_num)
    · simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] using top (h2 κ) hc he 3
    · simpa [Real.rpow_neg_one, abs_of_pos (show 0 < y from hy)] using hA y hy
  · rw [mellin_axis_eq_LSeries (h2 κ) hc he hk (by linarith), LSeries_congr hb]; exact e s hs

end GeneralLinearForms.ClassicalNewforms
