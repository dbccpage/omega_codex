import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.EntireFunctions.ProductDifferentiability

open Complex

namespace GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument
open GeneralLinearForms.ArchimedeanWhittakerIntegrals

lemma norm_exp_mul_le_on_strip (k s : ℂ) (σ₁ : ℝ) (hk : |k.im| ≤ Real.pi) (h1 : σ₁ ≤ s.re) (h2 : s.re ≤ σ₁ + 1) :
    ‖exp (k * s)‖ ≤ Real.exp (|k.re| * (|σ₁| + 1)) * Real.exp (Real.pi * |s.im|) := by
  rw [norm_exp, ← Real.exp_add, Real.exp_le_exp, mul_re]
  have a1 : |s.re| ≤ |σ₁| + 1 := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le σ₁]
    · linarith [le_abs_self σ₁]
  have a2 : k.re * s.re ≤ |k.re| * (|σ₁| + 1) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left a1 (abs_nonneg _))
  have a3 : -(k.im * s.im) ≤ Real.pi * |s.im| :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  linarith

lemma glob (P : ℂ → ℂ) (hc : Continuous P) (hp : ∀ s, P (s + 1) = P s) (σ₁ T C3 θ : ℝ) (hθ : 0 ≤ θ)
    (hb : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₁ + 1 → T ≤ |s.im| → ‖P s‖ ≤ C3 * Real.exp (θ * |s.im|)) :
    ∃ Ct : ℝ, ∀ s : ℂ, ‖P s‖ ≤ Ct * Real.exp (θ * |s.im|) := by
  have hK : IsCompact (Set.Icc σ₁ (σ₁ + 1) ×ℂ Set.Icc (-T) T) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max (max C0 C3) 0, fun s => ?_⟩
  have hper : Function.Periodic P 1 := hp
  let n : ℤ := ⌊s.re - σ₁⌋
  have e : P (s - n * 1) = P s := hper.sub_int_mul_eq n
  have him : (s - n * 1).im = s.im := by simp
  have hre : (s - n * 1).re = s.re - n := by simp
  have f1 := Int.floor_le (s.re - σ₁)
  have f2 := Int.lt_floor_add_one (s.re - σ₁)
  have hE : 1 ≤ Real.exp (θ * |s.im|) := Real.one_le_exp (by positivity)
  rw [← e]
  by_cases hT : T ≤ |s.im|
  · have := hb (s - n * 1) (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; exact hT)
    rw [him] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · have hm : (s - n * 1) ∈ Set.Icc σ₁ (σ₁ + 1) ×ℂ Set.Icc (-T) T := by
      rw [mem_reProdIm, him, hre]
      push Not at hT
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hT.le⟩
    have h0 := hC0 _ hm
    have h1 : C0 ≤ max (max C0 C3) 0 := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ max (max C0 C3) 0 := le_max_right _ _
    nlinarith

lemma lin_ne (A : Multiset ℂ) (s : ℂ) (h : ∀ a ∈ A, (s + a).im ≠ 0) : (A.map fun a => s + a).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨a, ha, h1⟩ := Multiset.mem_map.1 h0
  exact h a ha (by rw [h1]; rfl)

lemma im_ne (a s : ℂ) (T : ℝ) (h : |a.im| ≤ T) (hs : T < |s.im|) : (s + a).im ≠ 0 := by
  intro h0
  rw [add_im] at h0
  have : s.im = -a.im := by linarith
  rw [this, abs_neg] at hs
  linarith

lemma pB_neg_sub_nat_eq_zero (B : Multiset ℂ) (b : ℂ) (hb : b ∈ B) (K : ℕ) : pB B (-b - K) = 0 := by
  unfold pB
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.2
  refine ⟨b, hb, ?_⟩
  rw [show -b - (K : ℂ) + b = -(K : ℂ) by ring, Gamma_neg_nat_eq_zero, inv_zero]

lemma hib (hq : GammaQuotientPolynomialGrowth) (g : ℂ → ℂ) (A B : Multiset ℂ) (k : ℂ) (σ₁ C : ℝ) (hAB : A.card = B.card) (hk : |k.im| ≤ Real.pi)
    (hg : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₁ + 1 → ‖g s‖ ≤ C * Real.exp |s.im|) :
    ∃ T C3 : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₁ + 1 → T ≤ |s.im| →
      ‖g s * pA A s * pB B s * exp (k * s)‖ ≤ C3 * Real.exp ((Real.pi + 2) * |s.im|) := by
  obtain ⟨T, C2, N, hC2, h2⟩ := exists_polynomial_bound_products_in_strip hq σ₁ (σ₁ + 1) A B hAB
  obtain ⟨K, hK, hpe⟩ := exists_polynomial_le_const_mul_exponential N 1 one_pos
  refine ⟨T, C * (C2 * K) * Real.exp (|k.re| * (|σ₁| + 1)), fun s hs1 hs2 hT => ?_⟩
  have b1 := hg s hs1 hs2
  have b2 := h2 s hs1 hs2 hT
  have b3 := norm_exp_mul_le_on_strip k s σ₁ hk hs1 hs2
  have b4 := hpe |s.im| (abs_nonneg _)
  rw [one_mul] at b4
  have b5 : ‖pA A s * pB B s‖ ≤ C2 * K * Real.exp |s.im| :=
    b2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b4 hC2)
  have e : g s * pA A s * pB B s * exp (k * s) = g s * (pA A s * pB B s) * exp (k * s) := by ring
  rw [e, norm_mul, norm_mul]
  have c1 : ‖g s‖ * ‖pA A s * pB B s‖ ≤ (C * Real.exp |s.im|) * (C2 * K * Real.exp |s.im|) :=
    mul_le_mul b1 b5 (norm_nonneg _) ((norm_nonneg _).trans b1)
  have c2 := mul_le_mul c1 b3 (norm_nonneg _) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans c1)
  refine c2.trans (le_of_eq ?_)
  rw [show (Real.pi + 2) * |s.im| = |s.im| + |s.im| + Real.pi * |s.im| by ring, Real.exp_add, Real.exp_add]
  ring

end GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument
