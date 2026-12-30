import Mathlib

open Complex

namespace GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument

lemma exT (A : Multiset ℂ) (f : ℂ → ℝ) : ∃ T : ℝ, ∀ a ∈ A, f a ≤ T := by
  induction A using Multiset.induction with
  | empty => exact ⟨0, by simp⟩
  | cons a A ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨max T (f a), fun x hx => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact le_max_right _ _
    · exact (hT x hx).trans (le_max_left _ _)

lemma exists_polynomial_le_const_mul_exponential (N : ℕ) (α : ℝ) (hα : 0 < α) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → (1 + α * t) ^ N ≤ K * Real.exp t := by
  refine ⟨N.factorial * Real.exp (1 / α) * α ^ N, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp ((1 + α * t) / α) (by positivity) N
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  have h2 : (1 + α * t) / α = 1 / α + t := by field_simp
  rw [h2, Real.exp_add] at h
  linarith

lemma differentiableAt_multiset_map_prod (A : Multiset ℂ) (f : ℂ → ℂ → ℂ) (s : ℂ) (h : ∀ a ∈ A, DifferentiableAt ℂ (f a) s) :
    DifferentiableAt ℂ (fun z => (A.map fun a => f a z).prod) s := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a A)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

lemma ident (g : ℂ → ℂ) (hg : Differentiable ℂ g) (T : ℝ) (h : ∀ s : ℂ, T < s.im → g s = 0) : ∀ s, g s = 0 := by
  have ha : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hz : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun z _ => analyticAt_const
  have he : g =ᶠ[nhds (((T + 1 : ℝ) : ℂ) * I)] fun _ => 0 := by
    have ho : IsOpen {s : ℂ | T < s.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [ho.mem_nhds (show T < (((T + 1 : ℝ) : ℂ) * I).im by simp)] with s hs using h s hs
  intro s
  exact congrFun (ha.eq_of_eventuallyEq hz he) s

lemma ext (p : ℂ → ℂ) (M : ℝ) (hd : ∀ s : ℂ, s.re < M → DifferentiableAt ℂ p s)
    (hp : ∀ s : ℂ, s.re < M → p (s - 1) = p s) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ s, P (s + 1) = P s) ∧ ∀ s : ℂ, ∃ K : ℕ, (s - (K : ℂ)).re < M ∧ P s = p (s - K) := by
  have h1 : ∀ (j : ℕ) (z : ℂ), z.re < M → p (z - j) = p z := by
    intro j
    induction j with
    | zero => intro z _; simp
    | succ j ih =>
      intro z hz
      have : z - ((j + 1 : ℕ) : ℂ) = (z - j) - 1 := by push_cast; ring
      rw [this, hp, ih z hz]
      simp only [sub_re, natCast_re]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
  let Nn : ℂ → ℕ := fun s => ⌈s.re - M⌉₊ + 1
  have hN : ∀ s : ℂ, (s - Nn s).re < M := by
    intro s
    have := Nat.le_ceil (s.re - M)
    simp only [Nn, sub_re, natCast_re]
    push_cast
    linarith
  have h2 : ∀ (s : ℂ) (K : ℕ), (s - K).re < M → p (s - Nn s) = p (s - K) := by
    intro s K hK
    rw [← h1 K _ (hN s), ← h1 (Nn s) _ hK]
    congr 1
    ring
  refine ⟨fun s => p (s - Nn s), ?_, ?_, fun s => ⟨Nn s, hN s, rfl⟩⟩
  · intro s0
    let K := Nn s0 + 1
    have hK : (s0 - K).re < M - 1 := by
      have := hN s0
      simp only [sub_re, natCast_re, K] at this ⊢
      push_cast
      linarith
    have ho : IsOpen {s : ℂ | s.re < s0.re + 1} := isOpen_lt Complex.continuous_re continuous_const
    have he : (fun s => p (s - Nn s)) =ᶠ[nhds s0] fun s => p (s - K) := by
      filter_upwards [ho.mem_nhds (show s0.re < s0.re + 1 by linarith)] with s hs
      apply h2
      simp only [sub_re, natCast_re] at hK hs ⊢
      linarith
    refine DifferentiableAt.congr_of_eventuallyEq ?_ he
    have hd0 : DifferentiableAt ℂ p (s0 - K) := hd _ (by linarith)
    exact DifferentiableAt.comp s0 (f := fun s : ℂ => s - K) hd0 (by fun_prop)
  · intro s
    show p (s + 1 - Nn (s + 1)) = p (s - Nn s)
    rw [h2 (s + 1) (Nn s + 1)]
    · congr 1; push_cast; ring
    · have := hN s
      simp only [sub_re, natCast_re, add_re, one_re] at this ⊢
      push_cast
      linarith

end GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument
