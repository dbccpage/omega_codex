import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open Filter Complex
open scoped Topology Classical

namespace GeneralLinearForms.Proofs₂.GammaFactorDivisor
open GeneralLinearForms.ArchimedeanParameters

noncomputable def hh (w : ℂ) : ℂ := (Gammaℂ w)⁻¹
noncomputable def aa (w : ℂ) : ℕ := if ∃ m : ℕ, w = -m then 1 else 0

theorem gz (s : ℂ) : hh s = 0 ↔ ∃ m : ℕ, s = -m := by
  unfold hh
  rw [inv_eq_zero, Complex.Gammaℂ_def, mul_eq_zero, Complex.Gamma_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exfalso
      rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · have : (2 * (Real.pi : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero]
        exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (x := 2 * (Real.pi : ℂ)) (y := -s)
          (by intro t; rw [t, Complex.cpow_zero] at h; exact one_ne_zero h)).2 this h
    · exact h
  · exact Or.inr

theorem hd : Differentiable ℂ hh := Complex.differentiable_Gammaℂ_inv

theorem pi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

theorem hrec (w : ℂ) : hh w = hh (w + 1) * w / (2 * Real.pi) := by
  by_cases h : w = 0
  · subst h; rw [(gz 0).2 ⟨0, by simp⟩]; simp
  · unfold hh
    rw [Complex.Gammaℂ_add_one h]
    by_cases g : Gammaℂ w = 0
    · rw [g]; simp
    · have := pi0
      field_simp

theorem fac (m : ℕ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, hh w = (w + m) * g w) ∧ g (-m) ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨fun w => hh (w + 1) / (2 * Real.pi), ?_, ?_, ?_⟩
    · exact (hd.comp (by fun_prop)).div_const _
    · intro w; rw [hrec w]; push_cast; ring
    · simp only [Nat.cast_zero, neg_zero, zero_add]
      refine div_ne_zero ?_ (mul_ne_zero two_ne_zero pi0)
      intro h
      obtain ⟨m, hm⟩ := (gz 1).1 h
      have := congrArg Complex.re hm
      simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  | succ m ih =>
    obtain ⟨g, g1, g2, g3⟩ := ih
    refine ⟨fun w => g (w + 1) * w / (2 * Real.pi), ?_, ?_, ?_⟩
    · exact ((g1.comp (by fun_prop)).mul differentiable_id).div_const _
    · intro w; rw [hrec w, g2 (w + 1)]; push_cast; ring
    · have e : (-((m + 1 : ℕ) : ℂ) + 1) = -(m : ℂ) := by push_cast; ring
      show g (-((m + 1 : ℕ) : ℂ) + 1) * (-((m + 1 : ℕ) : ℂ)) / (2 * Real.pi) ≠ 0
      rw [e]
      refine div_ne_zero (mul_ne_zero g3 ?_) (mul_ne_zero two_ne_zero pi0)
      rw [neg_ne_zero]; exact_mod_cast Nat.succ_ne_zero m

theorem analyticOrderAt_invGamma_affine (ε q s₀ : ℂ) (hε : ε ≠ 0) : analyticOrderAt (fun s => hh (ε * s + q)) s₀ = (aa (ε * s₀ + q) : ℕ∞) := by
  have hdf : Differentiable ℂ fun s => hh (ε * s + q) := hd.comp (by fun_prop)
  unfold aa
  by_cases h : ∃ m : ℕ, ε * s₀ + q = -m
  · rw [if_pos h]
    obtain ⟨m, hm⟩ := h
    obtain ⟨g, g1, g2, g3⟩ := fac m
    rw [(hdf.analyticAt s₀).analyticOrderAt_eq_natCast]
    refine ⟨fun s => ε * g (ε * s + q), ((g1.comp (by fun_prop : Differentiable ℂ fun s => ε * s + q)).const_mul ε).analyticAt s₀, ?_, ?_⟩
    · show ε * g (ε * s₀ + q) ≠ 0
      rw [hm]; exact mul_ne_zero hε g3
    · refine Eventually.of_forall fun s => ?_
      show hh (ε * s + q) = (s - s₀) ^ 1 • (ε * g (ε * s + q))
      rw [g2, pow_one, smul_eq_mul]
      have : (m : ℂ) = -(ε * s₀ + q) := by rw [hm]; ring
      rw [this]; ring
  · rw [if_neg h, Nat.cast_zero, (hdf.analyticAt s₀).analyticOrderAt_eq_zero]
    exact fun e => h ((gz _).1 e)

theorem ord_mprod {α : Type} (T : Multiset α) (f : α → ℂ → ℂ) (z : ℂ) (hf : ∀ t, Differentiable ℂ (f t)) :
    Differentiable ℂ (fun s => (T.map fun t => f t s).prod) ∧
    analyticOrderAt (fun s => (T.map fun t => f t s).prod) z = (T.map fun t => analyticOrderAt (f t) z).sum := by
  induction T using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    exact ⟨differentiable_const _, (analyticAt_const.analyticOrderAt_eq_zero).2 one_ne_zero⟩
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨(hf a).mul ih.1, ?_⟩
    rw [← ih.2]
    exact analyticOrderAt_mul ((hf a).analyticAt z) (ih.1.analyticAt z)

noncomputable def AA (T : Multiset ℂ) (s : ℂ) : ℕ := (T.map fun p => aa (s + p)).sum
noncomputable def BB (T : Multiset ℂ) (s : ℂ) : ℕ := (T.map fun p => aa (1 - s - p)).sum

theorem analyticOrderAt_prod_inv_Gamma_complex_add (T : Multiset ℂ) (s₀ : ℂ) : Differentiable ℂ (fun s => (T.map fun p => (Gammaℂ (s + p))⁻¹).prod) ∧
    analyticOrderAt (fun s => (T.map fun p => (Gammaℂ (s + p))⁻¹).prod) s₀ = (AA T s₀ : ℕ∞) := by
  have hf : ∀ p : ℂ, Differentiable ℂ fun s => (Gammaℂ (s + p))⁻¹ := fun p => hd.comp (by fun_prop)
  refine ⟨(ord_mprod T _ s₀ hf).1, ?_⟩
  rw [(ord_mprod T _ s₀ hf).2]
  unfold AA
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  have := analyticOrderAt_invGamma_affine 1 p s₀ one_ne_zero
  simp only [one_mul] at this
  exact this

theorem analyticOrderAt_prod_inv_Gamma_complex_one_sub (T : Multiset ℂ) (s₀ : ℂ) : Differentiable ℂ (fun s => (T.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod) ∧
    analyticOrderAt (fun s => (T.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod) s₀ = (BB T s₀ : ℕ∞) := by
  have hf : ∀ p : ℂ, Differentiable ℂ fun s => (Gammaℂ (1 - s - p))⁻¹ := fun p => hd.comp (by fun_prop)
  refine ⟨(ord_mprod T _ s₀ hf).1, ?_⟩
  rw [(ord_mprod T _ s₀ hf).2]
  unfold BB
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  have := analyticOrderAt_invGamma_affine (-1) (1 - p) s₀ (neg_ne_zero.2 one_ne_zero)
  have e : ∀ s : ℂ, -1 * s + (1 - p) = 1 - s - p := fun s => by ring
  simp only [e] at this
  exact this

theorem aw (w : ℂ) : aa w = aa (w + 1) + if w = 0 then 1 else 0 := by
  unfold aa
  by_cases h0 : w = 0
  · subst h0
    have h1 : ∃ m : ℕ, (0 : ℂ) = -m := ⟨0, by simp⟩
    have h2 : ¬ ∃ m : ℕ, (0 : ℂ) + 1 = -m := by
      rintro ⟨m, hm⟩
      have := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [if_pos h1, if_neg h2, if_pos rfl]
  · rw [if_neg h0, add_zero]
    have : (∃ m : ℕ, w = -m) ↔ ∃ m : ℕ, w + 1 = -m := by
      constructor
      · rintro ⟨m, hm⟩
        cases m with
        | zero => exact absurd (by simpa using hm) h0
        | succ m => exact ⟨m, by rw [hm]; push_cast; ring⟩
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by push_cast; linear_combination hm⟩
    simp only [this]

theorem cs (T : Multiset ℂ) (s : ℂ) (φ : ℂ → ℂ) (hφ : ∀ p, φ p = 0 ↔ p = -s) : (T.map fun p => if φ p = 0 then 1 else 0).sum = T.count (-s) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, add_comm]
    congr 1
    by_cases e : t = -s
    · rw [if_pos ((hφ t).2 e), if_pos e.symm]
    · rw [if_neg (fun h => e ((hφ t).1 h)), if_neg (fun h => e h.symm)]

theorem AA_eq_add_one_add_count (T : Multiset ℂ) (s : ℂ) : AA T s = AA T (s + 1) + T.count (-s) := by
  unfold AA
  rw [← cs T s (fun p => s + p) (fun p => by constructor <;> intro h <;> linear_combination h), ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  rw [aw (s + p), show s + p + 1 = s + 1 + p by ring]

theorem BB_add_one_eq_add_count (T : Multiset ℂ) (s : ℂ) : BB T (s + 1) = BB T s + T.count (-s) := by
  unfold BB
  rw [← cs T s (fun p => 1 - (s + 1) - p) (fun p => by constructor <;> intro h <;> linear_combination -h), ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  rw [aw (1 - (s + 1) - p), show 1 - (s + 1) - p + 1 = 1 - s - p by ring]

theorem main : ComplexGammaQuotientDeterminesShifts := by
  intro T T' c b hc h
  have key : ∀ s, AA T s + BB T' s = AA T' s + BB T s := by
    intro s₀
    have e : (fun s => (T.map fun p => (Gammaℂ (s + p))⁻¹).prod * (T'.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod) =
        fun s => c * exp (b * s) * ((T'.map fun p => (Gammaℂ (s + p))⁻¹).prod * (T.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod) := funext h
    have o1 := analyticOrderAt_mul ((analyticOrderAt_prod_inv_Gamma_complex_add T s₀).1.analyticAt s₀) ((analyticOrderAt_prod_inv_Gamma_complex_one_sub T' s₀).1.analyticAt s₀)
    have o2 := analyticOrderAt_mul ((analyticOrderAt_prod_inv_Gamma_complex_add T' s₀).1.analyticAt s₀) ((analyticOrderAt_prod_inv_Gamma_complex_one_sub T s₀).1.analyticAt s₀)
    have d0 : Differentiable ℂ fun s => c * exp (b * s) := by fun_prop
    have o3 := analyticOrderAt_mul (d0.analyticAt s₀) (((analyticOrderAt_prod_inv_Gamma_complex_add T' s₀).1.mul (analyticOrderAt_prod_inv_Gamma_complex_one_sub T s₀).1).analyticAt s₀)
    have o4 : analyticOrderAt (fun s => c * exp (b * s)) s₀ = 0 :=
      ((d0.analyticAt s₀).analyticOrderAt_eq_zero).2 (mul_ne_zero hc (Complex.exp_ne_zero _))
    have f1 : analyticOrderAt (fun s => (T.map fun p => (Gammaℂ (s + p))⁻¹).prod * (T'.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod) s₀ = (AA T s₀ : ℕ∞) + BB T' s₀ := by
      rw [← (analyticOrderAt_prod_inv_Gamma_complex_add T s₀).2, ← (analyticOrderAt_prod_inv_Gamma_complex_one_sub T' s₀).2]; exact o1
    have f2 : analyticOrderAt (fun s => c * exp (b * s) * ((T'.map fun p => (Gammaℂ (s + p))⁻¹).prod * (T.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod)) s₀ = (AA T' s₀ : ℕ∞) + BB T s₀ := by
      rw [← (analyticOrderAt_prod_inv_Gamma_complex_add T' s₀).2, ← (analyticOrderAt_prod_inv_Gamma_complex_one_sub T s₀).2, ← zero_add (analyticOrderAt _ s₀ + analyticOrderAt _ s₀), ← o4, ← o2]; exact o3
    rw [e, f2] at f1
    exact_mod_cast f1.symm
  ext q
  have k1 := key (-q)
  have k2 := key (-q + 1)
  have a1 := AA_eq_add_one_add_count T (-q); have a2 := AA_eq_add_one_add_count T' (-q); have b1 := BB_add_one_eq_add_count T (-q); have b2 := BB_add_one_eq_add_count T' (-q)
  rw [neg_neg] at a1 a2 b1 b2
  omega

end GeneralLinearForms.Proofs₂.GammaFactorDivisor
