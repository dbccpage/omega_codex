import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.LaurentPolynomialOne
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.a5_fac
variable {x : LocalCorrespondence.LF}

theorem log_q_ne : Complex.log (x.q : ℂ) ≠ 0 := by
  have h : (x.q : ℂ) = ((x.q : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  have : (1 : ℝ) < x.q := by exact_mod_cast q_gt x
  exact_mod_cast (Real.log_pos this).ne'

theorem cpow_surj (u : ℂ) (hu : u ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = u := by
  refine ⟨-(Complex.log u / Complex.log (x.q : ℂ)), ?_⟩
  rw [neg_neg, Complex.cpow_def_of_ne_zero residueCard_cast_ne_zero₁₂, mul_div_cancel₀ _ log_q_ne, Complex.exp_log hu]

theorem only_zero_roots {A : ℂ[X]} (hA : A ≠ 0) (h : ∀ u, u ≠ 0 → A.eval u ≠ 0) :
    A = C A.leadingCoeff * X ^ A.natDegree := by
  have hr : A.roots = Multiset.replicate (Multiset.card A.roots) 0 :=
    Multiset.eq_replicate_of_mem fun b hb => by
      by_contra hb0
      exact h b hb0 ((mem_roots hA).1 hb)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := A) (IsAlgClosed.card_roots_eq_natDegree (k := ℂ))]
  rw [hr, Multiset.map_replicate, Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree (k := ℂ)]
  simp

theorem mono_of {ε : ℂ → ℂ}
    (hL : ∃ (p : ℂ[X]) (N : ℕ), ∀ s, ε s * ((x.q : ℂ) ^ (1 - s)) ^ N = p.eval ((x.q : ℂ) ^ (1 - s)))
    (hne : ∀ s, ε s ≠ 0) : ∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧ ∀ s, ε s = c * ((x.q : ℂ) ^ (-s)) ^ j := by
  obtain ⟨p, N, hp⟩ := hL
  have hsplit : ∀ s : ℂ, (x.q : ℂ) ^ (1 - s) = x.q * (x.q : ℂ) ^ (-s) := by
    intro s; rw [sub_eq_add_neg, Complex.cpow_add _ _ residueCard_cast_ne_zero₁₂, Complex.cpow_one]
  let A := p.comp (C (x.q : ℂ) * X)
  have hA : ∀ s, ε s * (x.q * (x.q : ℂ) ^ (-s)) ^ N = A.eval ((x.q : ℂ) ^ (-s)) := by
    intro s
    rw [← hsplit, hp, eval_comp, eval_mul, eval_C, eval_X, hsplit]
  have hroot : ∀ u, u ≠ 0 → A.eval u ≠ 0 := by
    intro u hu
    obtain ⟨s, rfl⟩ := cpow_surj (x := x) u hu
    rw [← hA]
    exact mul_ne_zero (hne s) (pow_ne_zero _ (mul_ne_zero residueCard_cast_ne_zero₁₂ (residueCard_cpow_ne_zero₄ _)))
  have hA0 : A ≠ 0 := by
    intro h; apply hroot 1 one_ne_zero; rw [h, eval_zero]
  have hAe := only_zero_roots hA0 hroot
  refine ⟨A.leadingCoeff / (x.q : ℂ) ^ N, (A.natDegree : ℤ) - N,
    div_ne_zero (leadingCoeff_ne_zero.2 hA0) (pow_ne_zero _ residueCard_cast_ne_zero₁₂), fun s => ?_⟩
  have h := hA s
  rw [hAe, eval_mul, eval_C, eval_pow, eval_X] at h
  have hu0 : (x.q : ℂ) ^ (-s) ≠ 0 := residueCard_cpow_ne_zero₄ _
  have hq0 : (x.q : ℂ) ≠ 0 := residueCard_cast_ne_zero₁₂
  rw [zpow_sub₀ hu0, zpow_natCast, zpow_natCast]
  rw [mul_pow] at h
  field_simp
  linear_combination h

theorem epsilon_eq_monomial_of_functionalEquation {I : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ} (h : LocalCorrespondence.HasLocalFactors x I P Pd ε) :
    ∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧ ∀ s, ε s = c * ((x.q : ℂ) ^ (-s)) ^ j := by
  obtain ⟨⟨Ψ0, h0, hq0⟩, ⟨Ψ1, h1, hq1⟩, h3⟩ := h
  obtain ⟨e, e', he, he', ⟨c, hc⟩, hee⟩ := span_fst h3 h0
  obtain ⟨f, f', hf, hf', ⟨d, hd⟩, hff⟩ := span_snd h3 h1
  obtain ⟨-, c', hc'⟩ := hq0
  obtain ⟨-, d', hd'⟩ := hq1
  have e1 : ∀ s, e s = 1 := eq_one he ⟨max c c', fun s hs => by
    rw [hc s (lt_of_le_of_lt (le_max_left _ _) hs)]
    exact (hc' s (lt_of_le_of_lt (le_max_right _ _) hs)).symm⟩
  have f1 : ∀ s, f' s = 1 := eq_one hf' ⟨max d d', fun s hs => by
    rw [hd s (lt_of_le_of_lt (le_max_left _ _) hs)]
    exact (hd' s (lt_of_le_of_lt (le_max_right _ _) hs)).symm⟩
  have hne : ∀ s, ε s ≠ 0 := by
    intro s h0
    have := hff s
    rw [f1, h0, zero_mul] at this
    exact one_ne_zero this
  obtain ⟨p, N, hp⟩ := he'
  refine mono_of ⟨p, N, fun s => ?_⟩ hne
  have := hee s
  rw [e1, mul_one] at this
  rw [← this]
  exact hp (1 - s)

end ArtinGaloisProofs.a5_fac
