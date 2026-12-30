import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.EigenvalueBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

theorem esymm0 {R : Type} [CommRing R] (S : Multiset R) : S.esymm 0 = 1 := by simp [Multiset.esymm]

theorem root_bd {r : ℕ} (s : Fin r → ℂ) (u : Fin r → ℝ) (hu : ∀ k, 0 < u k) {M : ℝ} (hM : 0 < M)
    (he : ∀ i, 1 ≤ i → ‖(Finset.univ.val.map s).esymm i‖ ≤ (Finset.univ.val.map u).esymm i)
    (hp : ∏ k, (1 + u k / M) ≤ 2) (j : Fin r) : ‖s j‖ ≤ M := by
  by_contra hlt
  push Not at hlt
  set R := ‖s j‖ with hRdef
  have hR : 0 < R := hM.trans hlt
  have hcs : (Finset.univ.val.map s).card = r := by simp
  have hcu : (Finset.univ.val.map u).card = r := by simp
  have h0 : ∑ i ∈ Finset.range (r + 1), (Finset.univ.val.map s).esymm i * (-s j) ^ (r - i) = 0 := by
    have e := congrArg (Polynomial.eval (-s j)) (Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map s))
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_finsetSum, hcs] at e
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at e
    rw [← e]
    apply Multiset.prod_eq_zero
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply]
    exact ⟨j, Finset.mem_univ_val _, by simp⟩
  have hu0 : ∑ i ∈ Finset.range (r + 1), (Finset.univ.val.map u).esymm i * R ^ (r - i) = ∏ k, (R + u k) := by
    have e := congrArg (Polynomial.eval R) (Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map u))
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_finsetSum, hcu] at e
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Multiset.map_map,
      Function.comp_def, Polynomial.eval_add] at e
    rw [← e, Finset.prod_eq_multiset_prod]
  rw [Finset.sum_range_succ'] at h0 hu0
  simp only [esymm0, one_mul, Nat.sub_zero] at h0 hu0
  have hb : R ^ r ≤ ∑ i ∈ Finset.range r, (Finset.univ.val.map u).esymm (i + 1) * R ^ (r - (i + 1)) := by
    have h5 : (-s j) ^ r = -∑ i ∈ Finset.range r, (Finset.univ.val.map s).esymm (i + 1) * (-s j) ^ (r - (i + 1)) := by
      linear_combination h0
    calc R ^ r = ‖(-s j) ^ r‖ := by rw [norm_pow, norm_neg]
      _ = ‖∑ i ∈ Finset.range r, (Finset.univ.val.map s).esymm (i + 1) * (-s j) ^ (r - (i + 1))‖ := by
          rw [h5, norm_neg]
      _ ≤ ∑ i ∈ Finset.range r, ‖(Finset.univ.val.map s).esymm (i + 1) * (-s j) ^ (r - (i + 1))‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_pow, norm_neg]
          exact mul_le_mul_of_nonneg_right (he _ (by omega)) (by positivity)
  have h2 : 2 * R ^ r ≤ ∏ k, (R + u k) := by rw [← hu0]; linarith
  have h3 : ∏ k, (R + u k) = R ^ r * ∏ k, (1 + u k / R) := by
    have : R ^ r = ∏ _k : Fin r, R := by simp
    rw [this, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    field_simp
  have h4 : ∏ k, (1 + u k / R) < ∏ k, (1 + u k / M) := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j, Finset.mem_univ _⟩
    refine Finset.prod_lt_prod_of_nonempty₀ (fun k _ => by have := hu k; positivity) (fun k _ => ?_) hne
    have := hu k
    have : u k / R < u k / M := div_lt_div_of_pos_left this hM hlt
    linarith
  have hRr : 0 < R ^ r := pow_pos hR r
  have h6 : R ^ r * ∏ k, (1 + u k / R) < R ^ r * 2 := mul_lt_mul_of_pos_left (h4.trans_le hp) hRr
  linarith


section ProductBound
open SymplecticTransfer AdelicSymplecticBasics

theorem prod_le_exp {r : ℕ} (x : Fin r → ℝ) (hx : ∀ k, 0 ≤ x k) : ∏ k, (1 + x k) ≤ Real.exp (∑ k, x k) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun k _ => by linarith [hx k]) (fun k _ => by linarith [Real.add_one_le_exp (x k)])

theorem exp_six : Real.exp (6 / 10) ≤ 2 := by
  have h : (6 / 10 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  calc Real.exp (6 / 10) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h
    _ = 2 := Real.exp_log (by norm_num)

theorem two_rpow : (2 : ℝ) ^ (-(3 : ℝ) / 2) ≤ 4 / 10 := by
  have h1 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have h2 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), h1]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

variable {k : Type} [Field k] [NumberField k]

theorem x_eq (v : RamanujanSelberg.Pl k) (r : ℕ) (i : ℕ) :
    qv v ^ (((r : ℝ) - 1) / 2 - i) / qv v ^ (r : ℝ) = qv v ^ (-((r : ℝ) + 1) / 2) * qv v ^ (-(i : ℝ)) := by
  have hq := residueCard_pos₃ v
  rw [← Real.rpow_sub hq, ← Real.rpow_add hq]; congr 1; ring

theorem q_neg_le (v : RamanujanSelberg.Pl k) (i : ℕ) : qv v ^ (-(i : ℝ)) ≤ (1 / 2) ^ i := by
  have hq := two_le_residueCard₃ v
  rw [Real.rpow_neg (residueCard_pos₃ v).le, Real.rpow_natCast, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq i)

theorem sum_x_le (v : RamanujanSelberg.Pl k) {r : ℕ} (hr : 1 ≤ r) :
    ∑ i : Fin r, qv v ^ (((r : ℝ) - 1) / 2 - (i : ℕ)) / qv v ^ (r : ℝ) ≤ 6 / 10 := by
  have hq := two_le_residueCard₃ v
  have hq0 := residueCard_pos₃ v
  simp_rw [x_eq v r]
  rw [← Finset.mul_sum]
  set Ssum := ∑ i : Fin r, qv v ^ (-((i : ℕ) : ℝ)) with hSs
  set a := qv v ^ (-((r : ℝ) + 1) / 2) with ha
  have ha0 : 0 ≤ a := by positivity
  have hs : Ssum ≤ ∑ i : Fin r, (1 / 2 : ℝ) ^ (i : ℕ) :=
    Finset.sum_le_sum fun i _ => q_neg_le v i
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ i)] at hs
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · interval_cases r
    ·
      have : a = (qv v)⁻¹ := by rw [ha]; norm_num [Real.rpow_neg_one]
      simp only [Finset.sum_range_one, pow_zero] at hs
      have h1 : (qv v)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hq0 (by norm_num)]; linarith
      calc a * _ ≤ a * 1 := mul_le_mul_of_nonneg_left hs ha0
        _ ≤ 6 / 10 := by rw [this, mul_one]; linarith
    ·
      have h1 : a ≤ 4 / 10 := by
        rw [ha]
        refine le_trans ?_ two_rpow
        rw [show -((2 : ℕ) + 1 : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
      norm_num at hs
      calc a * _ ≤ a * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) ha0
        _ ≤ 6 / 10 := by nlinarith
  · have h1 : a ≤ 1 / 4 := by
      have : a ≤ qv v ^ (-2 : ℝ) := by
        rw [ha]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (3 : ℝ) ≤ r := by exact_mod_cast h3
          linarith)
      refine this.trans ?_
      rw [Real.rpow_neg hq0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hg : ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le r
    calc a * _ ≤ a * 2 := mul_le_mul_of_nonneg_left (hs.trans hg) ha0
      _ ≤ 6 / 10 := by nlinarith

theorem prod_t0_le (v : RamanujanSelberg.Pl k) {r : ℕ} (hr : 1 ≤ r) :
    ∏ i : Fin r, (1 + qv v ^ (((r : ℝ) - 1) / 2 - (i : ℕ)) / qv v ^ (r : ℝ)) ≤ 2 :=
  (prod_le_exp _ fun i => by have := residueCard_pos₃ v; positivity).trans
    ((Real.exp_le_exp.2 (sum_x_le v hr)).trans exp_six)

end ProductBound
end ArtinGaloisProofs.HeckeSpectralMeasurePair
