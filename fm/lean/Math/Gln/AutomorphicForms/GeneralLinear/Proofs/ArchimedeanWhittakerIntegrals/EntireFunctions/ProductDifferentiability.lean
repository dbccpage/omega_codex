import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.EntireFunctions.PeriodicExtension

open Complex

namespace GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument
open GeneralLinearForms.ArchimedeanWhittakerIntegrals

noncomputable def pA (A : Multiset ℂ) (s : ℂ) : ℂ := (A.map fun a => Gamma (1 - s - a)).prod
noncomputable def pB (B : Multiset ℂ) (s : ℂ) : ℂ := (B.map fun b => (Gamma (s + b))⁻¹).prod

lemma gA (A : Multiset ℂ) (s : ℂ) (h : ∀ a ∈ A, s + a ≠ 0) :
    pA A s = (-1) ^ A.card * (A.map fun a => s + a).prod * pA A (s + 1) := by
  unfold pA
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [ih fun x hx => h x (Multiset.mem_cons_of_mem hx)]
    have h0 : -s - a ≠ 0 := by
      intro h1
      apply h a (Multiset.mem_cons_self a A)
      linear_combination -h1
    have h1 : Gamma (1 - s - a) = (-s - a) * Gamma (1 - (s + 1) - a) := by
      rw [show 1 - s - a = (-s - a) + 1 by ring, Gamma_add_one _ h0, show 1 - (s + 1) - a = -s - a by ring]
    rw [h1]
    ring

lemma gB (B : Multiset ℂ) (s : ℂ) : pB B s = (B.map fun b => s + b).prod * pB B (s + 1) := by
  unfold pB
  induction B using Multiset.induction with
  | empty => simp
  | cons b B ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [ih, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + b), show s + b + 1 = s + 1 + b by ring]
    ring

lemma hfe (g : ℂ → ℂ) (A B : Multiset ℂ) (c s : ℂ)
    (fe : g s * (A.map fun a => s + a).prod * (B.map fun b => s + b).prod = c * g (s + 1)) (h : ∀ a ∈ A, s + a ≠ 0) :
    g s * pA A s * pB B s = ((-1) ^ A.card * c) * (g (s + 1) * pA A (s + 1) * pB B (s + 1)) := by
  rw [gA A s h, gB B s]
  linear_combination ((-1) ^ A.card * pA A (s + 1) * pB B (s + 1)) * fe

lemma exists_polynomial_bound_products_in_strip (hq : GammaQuotientPolynomialGrowth) (σ₁ σ₂ : ℝ) (A : Multiset ℂ) : ∀ B : Multiset ℂ, A.card = B.card →
    ∃ (T C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → T ≤ |s.im| → ‖pA A s * pB B s‖ ≤ C * (1 + |s.im|) ^ N := by
  induction A using Multiset.induction with
  | empty =>
    intro B hB
    have : B = 0 := Multiset.card_eq_zero.1 (by simpa using hB.symm)
    subst this
    exact ⟨0, 1, 0, zero_le_one, fun s _ _ _ => by simp [pA, pB]⟩
  | cons a A ih =>
    intro B hB
    have hpos : 0 < B.card := by rw [← hB]; simp
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨T, C, N, hC, hh⟩ := ih B' (by simpa using hB)
    obtain ⟨C1, N1, h1⟩ := hq a b σ₁ σ₂
    refine ⟨max T (1 + |a.im|), |C1| * C, N1 + N, by positivity, fun s hs1 hs2 hT => ?_⟩
    have e : pA (a ::ₘ A) s * pB (b ::ₘ B') s = (Gamma (1 - s - a) * (Gamma (s + b))⁻¹) * (pA A s * pB B' s) := by
      simp only [pA, pB, Multiset.map_cons, Multiset.prod_cons]; ring
    rw [e, norm_mul]
    have k1 := h1 s hs1 hs2 ((le_max_right _ _).trans hT)
    have k2 := hh s hs1 hs2 ((le_max_left _ _).trans hT)
    have k3 : C1 * |s.im| ^ N1 ≤ |C1| * (1 + |s.im|) ^ N1 := by
      apply mul_le_mul (le_abs_self _) _ (by positivity) (abs_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    calc _ ≤ (|C1| * (1 + |s.im|) ^ N1) * (C * (1 + |s.im|) ^ N) :=
          mul_le_mul (k1.trans k3) k2 (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring

lemma pA_ne_zero_of_im_ne_zero (A : Multiset ℂ) (s : ℂ) (h : ∀ a ∈ A, (s + a).im ≠ 0) : pA A s ≠ 0 := by
  unfold pA
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨a, ha, h1⟩ := Multiset.mem_map.1 h0
  refine Gamma_ne_zero (fun m hm => h a ha ?_) h1
  have := congrArg Complex.im hm
  simp at this ⊢
  linarith

lemma pB_ne_zero_of_im_ne_zero (B : Multiset ℂ) (s : ℂ) (h : ∀ b ∈ B, (s + b).im ≠ 0) : pB B s ≠ 0 := by
  unfold pB
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨b, hb, h1⟩ := Multiset.mem_map.1 h0
  refine Gamma_ne_zero (fun m hm => h b hb ?_) (inv_eq_zero.1 h1)
  have := congrArg Complex.im hm
  simpa using this

lemma differentiableAt_pA (A : Multiset ℂ) (s : ℂ) (h : ∀ a ∈ A, (s + a).re < 0) : DifferentiableAt ℂ (pA A) s := by
  apply differentiableAt_multiset_map_prod A (fun a z => Gamma (1 - z - a)) s
  intro a ha
  have hd : DifferentiableAt ℂ Gamma (1 - s - a) := by
    apply differentiableAt_Gamma
    intro m hm
    have := congrArg Complex.re hm
    have h2 := h a ha
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp at this h2
    linarith
  exact DifferentiableAt.comp s (f := fun z : ℂ => 1 - z - a) hd (by fun_prop)

lemma differentiable_pB (B : Multiset ℂ) : Differentiable ℂ (pB B) := by
  intro s
  apply differentiableAt_multiset_map_prod B (fun b z => (Gamma (z + b))⁻¹) s
  intro b _
  have hd : DifferentiableAt ℂ (fun z => (Gamma z)⁻¹) (s + b) := differentiable_one_div_Gamma _
  exact DifferentiableAt.comp s (f := fun z : ℂ => z + b) hd (by fun_prop)

end GeneralLinearForms.Proofs₂.PeriodicLiouvilleArgument
