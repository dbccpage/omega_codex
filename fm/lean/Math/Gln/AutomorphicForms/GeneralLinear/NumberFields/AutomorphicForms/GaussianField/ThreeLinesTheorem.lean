import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Steps
import Mathlib.Analysis.Complex.Hadamard

open NumberField Filter Complex RamanujanSelberg Topology

noncomputable section
namespace GeneralLinearForms.NoTransfers.Lines
open GeneralLinearForms.SatakeSystemBackground

theorem eul_bd (a : Multiset ℂ) (X : ℂ) (t : ℝ) (hX : ‖X‖ ≤ t) (ht : t ≤ 1 / 2) (ha : ∀ z ∈ a, ‖z‖ = 1) :
    Real.exp (-(2 * a.card * t)) ≤ ‖eulerFactorPolynomial a X‖ ∧ ‖eulerFactorPolynomial a X‖ ≤ Real.exp (2 * a.card * t) := by
  have t0 : 0 ≤ t := (norm_nonneg _).trans hX
  induction a using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons z a ih =>
    obtain ⟨i1, i2⟩ := ih fun w hw => ha w (Multiset.mem_cons_of_mem hw)
    have hz : ‖z * X‖ ≤ t := by rw [norm_mul, ha z (Multiset.mem_cons_self _ _), one_mul]; exact hX
    have e : eulerFactorPolynomial (z ::ₘ a) X = (1 - z * X) * eulerFactorPolynomial a X := by simp [eulerFactorPolynomial]
    have e2 : 2 * ((z ::ₘ a).card : ℝ) * t = 2 * t + 2 * a.card * t := by simp; ring
    have l : Real.exp (-(2 * t)) ≤ ‖1 - z * X‖ := by
      have h1 : 1 - t ≤ ‖1 - z * X‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z * X); rw [norm_one] at this; linarith
      have h2 := Real.add_one_le_exp (2 * t)
      refine le_trans ?_ h1
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      nlinarith
    have u : ‖1 - z * X‖ ≤ Real.exp (2 * t) := by
      have := norm_sub_le (1 : ℂ) (z * X); rw [norm_one] at this
      have h2 := Real.add_one_le_exp (2 * t)
      linarith
    rw [e, e2, norm_mul, neg_add, Real.exp_add, Real.exp_add]
    exact ⟨mul_le_mul l i1 (Real.exp_pos _).le (norm_nonneg _), mul_le_mul u i2 (norm_nonneg _) (Real.exp_pos _).le⟩

theorem euler_bd (k : Type) [Field k] [NumberField k] (N : ℕ) : ∃ K ≥ (1 : ℝ), ∀ (S : Finset (Pl k)) (α : Sys k) Λ, Flat S N α →
    IsEuler S (fun v => eulerFactorPolynomial (α v)) Λ → ∀ s : ℂ, 3 ≤ s.re → K⁻¹ ≤ ‖Λ s‖ ∧ ‖Λ s‖ ≤ K := by
  have q2 : ∀ v : Pl k, 2 ≤ q v := (Main.Top.numberFieldPlaces_residueCard_holds k).1
  have hs := Main.Top.number_field_places_second_quadratic_statement k 3 (by norm_num)
  have t0 : ∀ v : Pl k, 0 ≤ q v ^ (-3 : ℝ) := fun v => Real.rpow_nonneg (by linarith [q2 v]) _
  set T := ∑' v : Pl k, q v ^ (-3 : ℝ)
  have T0 : 0 ≤ T := tsum_nonneg t0
  refine ⟨Real.exp (2 * N * T), Real.one_le_exp (by positivity), fun S α Λ hF hE s h3 => ?_⟩
  have hP := (hE s (by linarith)).norm
  have loc : ∀ v : {v // v ∉ S}, Real.exp (-(2 * N * q v.1 ^ (-3 : ℝ))) ≤ ‖(eulerFactorPolynomial (α v) (qs v.1 s))⁻¹‖ ∧
      ‖(eulerFactorPolynomial (α v) (qs v.1 s))⁻¹‖ ≤ Real.exp (2 * N * q v.1 ^ (-3 : ℝ)) := by
    intro v
    have h2 := q2 v.1
    have hX : ‖qs v.1 s‖ ≤ q v.1 ^ (-3 : ℝ) := by
      rw [qs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)
    have ht : q v.1 ^ (-3 : ℝ) ≤ 1 / 2 := by
      calc _ ≤ q v.1 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ _ := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) h2
    obtain ⟨a, b⟩ := eul_bd (α v) _ _ hX ht (hF v v.2).2
    have c : 2 * ((α v).card : ℝ) * q v.1 ^ (-3 : ℝ) ≤ 2 * N * q v.1 ^ (-3 : ℝ) := by
      have : ((α v).card : ℝ) ≤ N := by exact_mod_cast (hF v v.2).1
      have := t0 v.1
      gcongr
    have p : 0 < ‖eulerFactorPolynomial (α v) (qs v.1 s)‖ := (Real.exp_pos _).trans_le a
    rw [norm_inv]
    constructor
    · rw [Real.exp_neg]; exact inv_anti₀ p (b.trans (Real.exp_le_exp.2 c))
    · rw [inv_le_comm₀ p (Real.exp_pos _), ← Real.exp_neg]; exact (Real.exp_le_exp.2 (by linarith)).trans a
  have sm : ∀ F : Finset {v // v ∉ S}, ∑ v ∈ F, 2 * N * q v.1 ^ (-3 : ℝ) ≤ 2 * N * T := by
    intro F
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_map F (Function.Embedding.subtype _) (fun v : Pl k => q v ^ (-3 : ℝ))).symm.trans_le (hs.sum_le_tsum _ fun v _ => t0 v)
  constructor
  · refine ge_of_tendsto' hP fun F => ?_
    rw [← Real.exp_neg]
    refine le_trans ?_ (Finset.prod_le_prod₀ (fun v _ => (Real.exp_pos _).le) fun v _ => (loc v).1)
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    exact Real.exp_le_exp.2 (neg_le_neg (sm F))
  · refine le_of_tendsto' hP fun F => ?_
    refine le_trans (Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => (loc v).2) ?_
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.2 (sm F)

open HadamardThreeLines in
theorem three (Λ : ℂ → ℂ) (hΛ : Differentiable ℂ Λ) (j D A : ℝ) (d : ℕ) (hj : 3 ≤ j) (hD : 1 ≤ D) (hA : 1 ≤ A)
    (h : ∀ s : ℂ, |s.re| ≤ j → ‖Λ s‖ ≤ D * A * ((1 + |s.im|) / 2) ^ d) (h3 : ∀ s : ℂ, s.re = 3 → ‖Λ s‖ ≤ D)
    (s : ℂ) (h1 : -2 ≤ s.re) (h2 : s.re ≤ 3) : ‖Λ s‖ ≤ ‖s + (j + 1 : ℝ)‖ ^ d * (D * A ^ (5 / (j + 3))) := by
  have n1 : ∀ z : ℂ, -j ≤ z.re → 1 ≤ ‖z + (j + 1 : ℝ)‖ := fun z hz =>
    le_trans (by simp; linarith) (re_le_norm _)
  have n2 : ∀ z : ℂ, -j ≤ z.re → (1 + |z.im|) / 2 ≤ ‖z + (j + 1 : ℝ)‖ := fun z hz => by
    have := abs_im_le_norm (z + (j + 1 : ℝ))
    rw [add_im, ofReal_im, add_zero] at this
    linarith [n1 z hz]
  have p : ∀ z : ℂ, -j ≤ z.re → 0 < ‖z + (j + 1 : ℝ)‖ ^ d := fun z hz => pow_pos (by linarith [n1 z hz]) _
  set f : ℂ → ℂ := fun z => Λ z / (z + (j + 1 : ℝ)) ^ d with hf
  have nf : ∀ z, ‖f z‖ = ‖Λ z‖ / ‖z + (j + 1 : ℝ)‖ ^ d := fun z => by simp only [hf, norm_div, norm_pow]
  have bd : ∀ z : ℂ, -j ≤ z.re → z.re ≤ 3 → ‖f z‖ ≤ D * A := fun z a b => by
    rw [nf, div_le_iff₀ (p z a)]
    refine (h z (abs_le.2 ⟨a, by linarith⟩)).trans ?_
    have := n2 z a
    gcongr
  have hd : DiffContOnCl ℂ f (verticalStrip (-j) 3) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by linarith)]
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ((hΛ z).div (by fun_prop) ?_)
    rw [← norm_pos_iff, norm_pow]; exact p z hz.1
  have key := norm_le_interp_of_mem_verticalClosedStrip' (f := f) (z := s) (a := D * A) (b := D) (l := -j) (u := 3) (by linarith)
    ⟨by linarith, h2⟩ hd ⟨D * A, by rintro _ ⟨z, hz, rfl⟩; exact bd z hz.1 hz.2⟩
    (fun z hz => bd z (le_of_eq (Eq.symm hz)) (by rw [show z.re = -j from hz]; linarith))
    (fun z hz => by
      have hz : z.re = 3 := hz
      rw [nf, div_le_iff₀ (p z (by linarith))]
      exact (h3 z hz).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (n1 z (by linarith)))))
  rw [nf, div_le_iff₀' (p s (by linarith))] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (p s (by linarith)).le)
  rw [Real.mul_rpow (by linarith) (by linarith), mul_right_comm, ← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA ?_) (by linarith)
  have : 1 - (s.re - -j) / (3 - -j) = (3 - s.re) / (j + 3) := by
    rw [sub_neg_eq_add, sub_neg_eq_add]
    have : (3 : ℝ) + j ≠ 0 := by linarith
    have : j + 3 ≠ 0 := by linarith
    field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end Lines
open GeneralLinearForms.SatakeSystemBackground

theorem s_lines : St_lines := by
  intro P N d C j hj
  obtain ⟨K, K1, hK⟩ := Lines.euler_bd ℚ N
  set D := max K (C * 2 ^ d)
  have KD : K ≤ D := le_max_left _ _
  refine ⟨(j + 9) ^ d * D * K, fun A hA α Λ hF hL h s hs => ?_⟩
  have hb := hK P α Λ hF hL.2
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have A1 : 1 ≤ A ^ (5 / (j + 3)) := Real.one_le_rpow hA (by positivity)
  have J1 : 1 ≤ (j + 9) ^ d := one_le_pow₀ (by linarith)
  have main : ‖Λ s‖ ≤ (j + 9) ^ d * (D * A ^ (5 / (j + 3))) := by
    rcases le_total 3 s.re with h3 | h3
    · refine (hb s h3).2.trans (KD.trans ?_)
      exact (le_mul_of_one_le_right (by linarith) A1).trans (le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) J1)
    · have r := (abs_re_le_norm (s - 3)).trans hs
      simp only [sub_re, re_ofNat] at r
      refine (Lines.three Λ hL.1 j D A d hj (by linarith) hA (fun z hz => ?_) (fun z hz => (hb z hz.ge).2.trans KD) s
        (by linarith [(abs_le.1 r).1]) h3).trans ?_
      · have := h z.re z.im hz
        rw [re_add_im] at this
        refine this.trans ?_
        have e : C * A * (1 + |z.im|) ^ d = C * 2 ^ d * A * ((1 + |z.im|) / 2) ^ d := by rw [div_pow]; field_simp
        rw [e]
        have : C * 2 ^ d ≤ D := le_max_right _ _
        gcongr
      · have : ‖s + (j + 1 : ℝ)‖ ≤ j + 9 := by
          have e : s + (j + 1 : ℝ) = (s - 3) + (j + 4 : ℝ) := by push_cast; ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        have : 0 ≤ D * A ^ (5 / (j + 3)) := mul_nonneg (by linarith) (by linarith)
        gcongr
  have l3 : 1 ≤ K * ‖Λ 3‖ := by
    have := (hb 3 (by simp)).1
    rwa [inv_le_iff_one_le_mul₀' (by linarith)] at this
  refine main.trans ((le_mul_of_one_le_right ((norm_nonneg _).trans main) l3).trans (le_of_eq (by ring)))

end GeneralLinearForms.NoTransfers
