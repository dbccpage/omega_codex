import Mathlib.Analysis.Complex.PhragmenLindelof
set_option autoImplicit false
open Complex Filter Set

namespace ArtinGaloisProofs.a13

lemma shift_facts (a b : ℝ) (z : ℂ) (ha : a ≤ z.re) (hb : z.re ≤ b) :
    1 ≤ ‖z + ((1 - a : ℝ) : ℂ)‖ ∧
    1 + ‖z‖ ≤ 2 * (1 + |a| + |b|) * ‖z + ((1 - a : ℝ) : ℂ)‖ ∧
    ‖z + ((1 - a : ℝ) : ℂ)‖ ≤ (1 + |1 - a|) * (1 + ‖z‖) := by
  set w : ℂ := z + ((1 - a : ℝ) : ℂ) with hw
  have hre : w.re = z.re + (1 - a) := by simp [hw]
  have him : w.im = z.im := by simp [hw]
  have h1 : 1 ≤ ‖w‖ := by
    have := abs_re_le_norm w
    have : (1 : ℝ) ≤ |w.re| := by rw [hre]; exact le_trans (by linarith) (le_abs_self _)
    linarith
  have h2 : |z.im| ≤ ‖w‖ := by rw [← him]; exact abs_im_le_norm w
  have hzre : |z.re| ≤ |a| + |b| := by
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h]; have := le_abs_self b; have := abs_nonneg a; linarith
    · rw [abs_of_nonpos h]; have := neg_abs_le a; have := abs_nonneg b; linarith
  refine ⟨h1, ?_, ?_⟩
  · have hz := norm_le_abs_re_add_abs_im z
    have hA : 0 ≤ |a| + |b| := by positivity
    nlinarith [abs_nonneg z.im]
  · calc ‖w‖ ≤ ‖z‖ + ‖((1 - a : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + |1 - a| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (1 + |1 - a|) * (1 + ‖z‖) := by nlinarith [norm_nonneg z, abs_nonneg (1 - a)]

lemma one_add_pow_le_exp_mul_exp (n : ℕ) (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) ^ n ≤ Real.exp ((n / c) * Real.exp (c * t)) := by
  have h1 : (1 + t) ^ n ≤ Real.exp t ^ n := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp t; linarith
  rw [← Real.exp_nat_mul] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have h2 : c * t ≤ Real.exp (c * t) := by have := Real.add_one_le_exp (c * t); linarith
  have h3 : t ≤ Real.exp (c * t) / c := by rw [le_div_iff₀ hc]; linarith
  calc (n : ℝ) * t ≤ n * (Real.exp (c * t) / c) := by
        exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
    _ = (n / c) * Real.exp (c * t) := by ring

theorem strip_poly (a b : ℝ) (hab : a < b) (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ (G : ℂ → ℂ) (A : ℝ),
    Differentiable ℂ G → (∃ (C : ℝ) (n : ℕ), ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖G z‖ ≤ C * (1 + |z.im|) ^ n) →
    (∀ z : ℂ, (z.re = a ∨ z.re = b) → ‖G z‖ ≤ A * (1 + ‖z‖) ^ m) →
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖G z‖ ≤ K * A * (1 + ‖z‖) ^ m := by
  set K0 : ℝ := 2 * (1 + |a| + |b|) with hK0
  have hK0p : 0 < K0 := by positivity
  refine ⟨K0 ^ m * (1 + |1 - a|) ^ m, by positivity, ?_⟩
  intro G A hG ⟨C, n, hCn⟩ hedge z hza hzb
  set c : ℂ := ((1 - a : ℝ) : ℂ) with hc
  have hA : 0 ≤ A := by
    have h := hedge (a : ℂ) (Or.inl (by simp))
    have hp : 0 < (1 + ‖(a : ℂ)‖) ^ m := by positivity
    by_contra hneg
    have hneg : A < 0 := lt_of_not_ge hneg
    have : A * (1 + ‖(a : ℂ)‖) ^ m < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [norm_nonneg (G a)]
  have hge1 : ∀ z : ℂ, a ≤ z.re → 1 ≤ ‖z + c‖ := by
    intro z hz
    have h := abs_re_le_norm (z + c)
    have : (z + c).re = z.re + (1 - a) := by simp [hc]
    have : (1 : ℝ) ≤ |(z + c).re| := by rw [this]; exact le_trans (by linarith) (le_abs_self _)
    linarith
  have hne : ∀ z : ℂ, a ≤ z.re → z + c ≠ 0 := by
    intro z hz h0
    have := hge1 z hz
    rw [h0, norm_zero] at this
    linarith
  set f : ℂ → ℂ := fun z => G z / (z + c) ^ m with hf
  have hdiff : DifferentiableOn ℂ f {z : ℂ | a ≤ z.re} :=
    hG.differentiableOn.div ((differentiable_id.add_const c).pow m).differentiableOn
      (fun z hz => pow_ne_zero _ (hne z hz))
  have hcl : closure (re ⁻¹' Ioo a b) ⊆ {z : ℂ | a ≤ z.re} := by
    rw [closure_preimage_re, closure_Ioo (ne_of_lt hab)]
    intro z hz; exact hz.1
  have hdc : DiffContOnCl ℂ f (re ⁻¹' Ioo a b) := (hdiff.mono hcl).diffContOnCl
  have hfz : ∀ z : ℂ, a ≤ z.re → ‖G z‖ = ‖f z‖ * ‖z + c‖ ^ m := by
    intro z hz
    have hp : ‖z + c‖ ^ m ≠ 0 := pow_ne_zero _ (by have := hge1 z hz; linarith)
    simp only [hf, norm_div, norm_pow]
    field_simp
  have hedge' : ∀ z : ℂ, (z.re = a ∨ z.re = b) → ‖f z‖ ≤ A * K0 ^ m := by
    intro z hz
    have hza' : a ≤ z.re := by rcases hz with h | h <;> linarith
    have hzb' : z.re ≤ b := by rcases hz with h | h <;> linarith
    obtain ⟨h1, h2, -⟩ := shift_facts a b z hza' hzb'
    have hpos : 0 < ‖z + c‖ ^ m := pow_pos (by linarith) m
    have hG' := hedge z hz
    have hfz' := hfz z hza'
    have key : ‖f z‖ * ‖z + c‖ ^ m ≤ A * K0 ^ m * ‖z + c‖ ^ m := by
      rw [← hfz']
      calc ‖G z‖ ≤ A * (1 + ‖z‖) ^ m := hG'
        _ ≤ A * (K0 * ‖z + c‖) ^ m := by
          apply mul_le_mul_of_nonneg_left _ hA
          exact pow_le_pow_left₀ (by positivity) h2 m
        _ = A * K0 ^ m * ‖z + c‖ ^ m := by rw [mul_pow]; ring
    exact le_of_mul_le_mul_right key hpos
  have hB : ∃ c' < Real.pi / (b - a), ∃ B, f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
      fun z ↦ Real.exp (B * Real.exp (c' * |z.im|)) := by
    have hba : 0 < b - a := by linarith
    set c' : ℝ := Real.pi / (2 * (b - a)) with hc'
    have hc'p : 0 < c' := by positivity
    refine ⟨c', ?_, (n : ℝ) / c', ?_⟩
    · rw [hc']
      apply div_lt_div_of_pos_left Real.pi_pos hba (by linarith)
    · apply Asymptotics.IsBigO.of_bound |C|
      rw [Filter.eventually_inf_principal]
      refine Filter.Eventually.of_forall fun z hz => ?_
      have hza' : a ≤ z.re := le_of_lt hz.1
      have hzb' : z.re ≤ b := le_of_lt hz.2
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := hge1 z hza'
      have hfle : ‖f z‖ ≤ ‖G z‖ := by
        simp only [hf, norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) (one_le_pow₀ h1)
      calc ‖f z‖ ≤ ‖G z‖ := hfle
        _ ≤ C * (1 + |z.im|) ^ n := hCn z hza' hzb'
        _ ≤ |C| * (1 + |z.im|) ^ n :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * Real.exp ((n / c') * Real.exp (c' * |z.im|)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le_exp_mul_exp n c' |z.im| hc'p (abs_nonneg _)) (abs_nonneg C)
  have hPL : ‖f z‖ ≤ A * K0 ^ m :=
    PhragmenLindelof.vertical_strip hdc hB (fun w hw => hedge' w (Or.inl hw))
      (fun w hw => hedge' w (Or.inr hw)) hza hzb
  obtain ⟨-, -, h3⟩ := shift_facts a b z hza hzb
  rw [hfz z hza]
  calc ‖f z‖ * ‖z + c‖ ^ m ≤ (A * K0 ^ m) * ((1 + |1 - a|) * (1 + ‖z‖)) ^ m := by
        apply mul_le_mul hPL (pow_le_pow_left₀ (norm_nonneg _) h3 m) (by positivity) (by positivity)
    _ = K0 ^ m * (1 + |1 - a|) ^ m * A * (1 + ‖z‖) ^ m := by
        rw [mul_pow (1 + |1 - a|) (1 + ‖z‖)]; ring

theorem half_poly (a b : ℝ) (hab : a < b) (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ (G : ℂ → ℂ) (A : ℝ),
    Differentiable ℂ G → (∃ (C : ℝ) (n : ℕ), ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖G z‖ ≤ C * (1 + |z.im|) ^ n) →
    (∀ z : ℂ, z.re = a → ‖G z‖ ≤ A * (1 + ‖z‖) ^ m) → (∀ z : ℂ, b ≤ z.re → ‖G z‖ ≤ A) →
    ∀ z : ℂ, a ≤ z.re → ‖G z‖ ≤ K * A * (1 + ‖z‖) ^ m := by
  obtain ⟨K, hK, hS⟩ := strip_poly a b hab m
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro G A hG hgr hla hrb z hz
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (hrb (b : ℂ) (by simp))
  have hp : 1 ≤ (1 + ‖z‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg z])
  rcases le_or_gt b z.re with hb | hb
  · calc ‖G z‖ ≤ A := hrb z hb
      _ = 1 * A * 1 := by ring
      _ ≤ max K 1 * A * (1 + ‖z‖) ^ m := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) hp zero_le_one
        exact mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hA
  · have hedge : ∀ w : ℂ, (w.re = a ∨ w.re = b) → ‖G w‖ ≤ A * (1 + ‖w‖) ^ m := by
      intro w hw
      rcases hw with hw | hw
      · exact hla w hw
      · have hpw : 1 ≤ (1 + ‖w‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg w])
        calc ‖G w‖ ≤ A := hrb w (le_of_eq hw.symm)
          _ = A * 1 := by ring
          _ ≤ A * (1 + ‖w‖) ^ m := mul_le_mul_of_nonneg_left hpw hA
    calc ‖G z‖ ≤ K * A * (1 + ‖z‖) ^ m := hS G A hG hgr hedge z hz hb.le
      _ ≤ max K 1 * A * (1 + ‖z‖) ^ m := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hA

end ArtinGaloisProofs.a13
