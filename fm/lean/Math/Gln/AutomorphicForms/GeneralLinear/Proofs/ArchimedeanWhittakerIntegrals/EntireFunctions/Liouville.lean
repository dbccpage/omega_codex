import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.EntireFunctions.StripProductBound

open Complex

namespace GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument
open GeneralLinearForms.ArchimedeanWhittakerIntegrals

lemma core (hper : St_per) (hq : GammaQuotientPolynomialGrowth) (g : ℂ → ℂ) (A B : Multiset ℂ) (c : ℂ) (σ₁ C : ℝ) (hg : Differentiable ℂ g)
    (hAB : A.card = B.card) (hpos : 0 < A.card)
    (fe : ∀ s, g s * (A.map fun a => s + a).prod * (B.map fun b => s + b).prod = c * g (s + 1))
    (hb : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₁ + 1 → ‖g s‖ ≤ C * Real.exp |s.im|) : ∀ s, g s = 0 := by
  obtain ⟨TA, hTA⟩ := exT A fun a => |a.im|
  obtain ⟨TB, hTB⟩ := exT B fun a => |a.im|
  obtain ⟨MA, hMA⟩ := exT A fun a => a.re
  have hiA : ∀ s : ℂ, TA < |s.im| → ∀ a ∈ A, (s + a).im ≠ 0 := fun s hs a ha => im_ne a s TA (hTA a ha) hs
  have hiB : ∀ s : ℂ, TB < |s.im| → ∀ a ∈ B, (s + a).im ≠ 0 := fun s hs a ha => im_ne a s TB (hTB a ha) hs
  have hup : ∀ s : ℂ, max TA TB < s.im → TA < |s.im| ∧ TB < |s.im| := fun s hs =>
    ⟨((le_max_left _ _).trans_lt hs).trans_le (le_abs_self _), ((le_max_right _ _).trans_lt hs).trans_le (le_abs_self _)⟩
  by_cases hc : c = 0
  · apply ident g hg (max TA TB)
    intro s hs
    have := fe s
    rw [hc, zero_mul, mul_assoc] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (mul_ne_zero (lin_ne A s (hiA s (hup s hs).1)) (lin_ne B s (hiB s (hup s hs).2)))
  set μ : ℂ := (-1) ^ A.card * c with hμ
  have hμ0 : μ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  set k : ℂ := log μ with hk
  have hek : exp k = μ := exp_log hμ0
  have hkim : |k.im| ≤ Real.pi := by rw [hk, log_im]; exact abs_arg_le_pi _
  let p : ℂ → ℂ := fun s => g s * pA A s * pB B s * exp (k * s)
  have pfe : ∀ s : ℂ, (∀ a ∈ A, s + a ≠ 0) → p s = p (s + 1) := by
    intro s h
    show g s * pA A s * pB B s * exp (k * s) = g (s + 1) * pA A (s + 1) * pB B (s + 1) * exp (k * (s + 1))
    rw [hfe g A B c s (fe s) h, mul_add, mul_one, exp_add, hek]
    ring
  have hre : ∀ s : ℂ, s.re < -MA → ∀ a ∈ A, (s + a).re < 0 := by
    intro s hs a ha
    have := hMA a ha
    rw [add_re]
    linarith
  obtain ⟨P, hPd, hPp, hPK⟩ := ext p (-MA)
    (fun s hs => ((hg s).mul (differentiableAt_pA A s (hre s hs))).mul (differentiable_pB B s) |>.mul (by fun_prop))
    (fun s hs => by
      have := pfe (s - 1) (fun a ha h0 => by
        have h1 := hre s hs a ha
        have h2 := congrArg Complex.re h0
        simp at h1 h2
        linarith)
      rw [this, sub_add_cancel])
  have hsh : ∀ s : ℂ, TA < |s.im| → ∀ K : ℕ, p (s - K) = p s := by
    intro s hs K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [← ih, pfe (s - ((K + 1 : ℕ) : ℂ))]
      · congr 1; push_cast; ring
      · intro a ha h0
        apply hiA s hs a ha
        have := congrArg Complex.im h0
        simpa using this
  have hE : ∀ s : ℂ, TA < |s.im| → P s = p s := by
    intro s hs
    obtain ⟨K, -, h⟩ := hPK s
    rw [h, hsh s hs K]
  obtain ⟨b, hbB⟩ := Multiset.card_pos_iff_exists_mem.1 (hAB ▸ hpos)
  have hz : P (-b) = 0 := by
    obtain ⟨K, -, h⟩ := hPK (-b)
    rw [h]
    show g _ * pA A _ * pB B (-b - K) * _ = 0
    rw [pB_neg_sub_nat_eq_zero B b hbB K]
    ring
  obtain ⟨T, C3, h3⟩ := hib hq g A B k σ₁ C hAB hkim hb
  obtain ⟨Ct, hCt⟩ := glob P hPd.continuous hPp σ₁ (max T (TA + 1)) C3 (Real.pi + 2) (by positivity) (by
    intro s h1 h2 hT
    rw [hE s (by linarith [(le_max_right T (TA + 1)).trans hT])]
    exact h3 s h1 h2 ((le_max_left _ _).trans hT))
  have hconst := hper P Ct (Real.pi + 2) hPd hPp (by linarith [Real.pi_gt_three]) hCt
  apply ident g hg (max TA TB)
  intro s hs
  have h0 : p s = 0 := by rw [← hE s (hup s hs).1, hconst s, ← hconst (-b), hz]
  have h1 : g s * pA A s * pB B s * exp (k * s) = 0 := h0
  have n1 := pA_ne_zero_of_im_ne_zero A s (hiA s (hup s hs).1)
  have n2 := pB_ne_zero_of_im_ne_zero B s (hiB s (hup s hs).2)
  have n3 := exp_ne_zero (k * s)
  simpa [n1, n2, n3] using h1

lemma scale₃ (A : Multiset ℂ) (τ s : ℂ) (hτ : τ ≠ 0) :
    (A.map fun a => τ * s + a).prod = τ ^ A.card * ((A.map fun a => a / τ).map fun a => s + a).prod := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [ih]
    field_simp
    ring

theorem main : St_per → GammaQuotientPolynomialGrowth → LiouvilleTypeTheorem := by
  intro hper hq g A B c τ σ₁ C N hg hτ hAB hpos fe hb
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  obtain ⟨K, hK, hpe⟩ := exists_polynomial_le_const_mul_exponential N τ hτ
  have hG := core hper hq (fun s => g (τ * s)) (A.map fun a => a / τ) (B.map fun a => a / τ)
    (c / ((τ : ℂ) ^ A.card * (τ : ℂ) ^ B.card)) (σ₁ / τ) (|C| * K)
    (hg.comp (by fun_prop)) (by simpa using hAB) (by simpa using hpos)
    (by
      intro s
      have h1 := fe (τ * s)
      rw [scale₃ A τ s hτc, scale₃ B τ s hτc] at h1
      rw [mul_add, mul_one, div_mul_eq_mul_div, ← h1]
      field_simp)
    (by
      intro s h1 h2
      have r : ((τ : ℂ) * s).re = τ * s.re := by simp
      have i : ((τ : ℂ) * s).im = τ * s.im := by simp
      rw [div_le_iff₀ hτ] at h1
      have h2' : τ * s.re ≤ σ₁ + τ := by
        have := mul_le_mul_of_nonneg_left h2 hτ.le
        rw [mul_add, mul_div_cancel₀ _ hτ.ne', mul_one] at this
        exact this
      have h3 := hb (τ * s) (by rw [r]; linarith) (by rw [r]; exact h2')
      rw [i, abs_mul, abs_of_pos hτ] at h3
      have h4 := hpe |s.im| (abs_nonneg _)
      calc _ ≤ C * (1 + τ * |s.im|) ^ N := h3
        _ ≤ |C| * (1 + τ * |s.im|) ^ N := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C| * (K * Real.exp |s.im|) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = _ := by ring)
  intro s
  have := hG (s / τ)
  simpa [mul_div_cancel₀ _ hτc] using this

end GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument
