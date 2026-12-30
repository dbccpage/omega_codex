import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.GammaFactors.PolynomialFactorisation

open Complex Polynomial GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorReduction

theorem comb (F G : ℂ → ℂ) (hF : HasPolynomialFactorisation F) (hG : HasPolynomialFactorisation G) : ∃ (q : ℂ[X]) (l l' : ℂ → ℂ), q ≠ 0 ∧ IsEntireFiniteOrderInStrips l ∧ IsEntireFiniteOrderInStrips l' ∧
    (∀ s, F s = q.eval s * l s ∧ G (-s) = q.eval s * l' s) ∧ ∀ s, ¬ (l s = 0 ∧ l' s = 0) := by
  obtain ⟨c, hF⟩ := hF
  obtain ⟨c', hG⟩ := hG
  obtain ⟨p, f, h1, h2, h3, h4, h5⟩ := hF (-(|c| + |c'| + 1))
  obtain ⟨p₂, g, -, h2', h3', h4', h5'⟩ := hG (-(|c| + |c'| + 1))
  have hQ : ∀ s, (p₂.comp (-X)).eval s = p₂.eval (-s) := by intro s; simp [eval_comp]
  obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left p (p₂.comp (-X))
  obtain ⟨Q', hQ'⟩ := EuclideanDomain.gcd_dvd_right p (p₂.comp (-X))
  have hb := EuclideanDomain.gcd_eq_gcd_ab p (p₂.comp (-X))
  generalize EuclideanDomain.gcdA p (p₂.comp (-X)) = u at hb
  generalize EuclideanDomain.gcdB p (p₂.comp (-X)) = v at hb
  generalize EuclideanDomain.gcd p (p₂.comp (-X)) = d at hb hp' hQ'
  have hd : d ≠ 0 := by rintro rfl; exact h1 (by simpa using hp')
  have hb' : p' * u + Q' * v = 1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one, mul_add, ← mul_assoc, ← mul_assoc, ← hp', ← hQ']; exact hb.symm
  have a1 := le_abs_self c
  have a2 := le_abs_self c'
  have a3 := abs_nonneg c
  have a4 := abs_nonneg c'
  refine ⟨d, fun s => p'.eval s * f s, fun s => Q'.eval s * g (-s), hd, finiteOrder_fun_mul _ _ (finiteOrder_polynomial_eval _) h2,
    finiteOrder_fun_mul _ _ (finiteOrder_polynomial_eval _) (finiteOrder_comp_neg _ h2'), fun s => ⟨?_, ?_⟩, ?_⟩
  · rw [h3, hp', eval_mul]; ring
  · rw [h3', ← hQ, hQ', eval_mul]; ring
  · rintro s ⟨e1, e2⟩
    have k1 : p'.eval s = 0 → s.re ≤ c := fun h => h4 s (by rw [hp', eval_mul, h, mul_zero])
    have k2 : Q'.eval s = 0 → -s.re ≤ c' := fun h => by
      simpa using h4' (-s) (by rw [← hQ, hQ', eval_mul, h, mul_zero])
    have k3 : g (-s) = 0 → -s.re ≤ -(|c| + |c'| + 1) := fun h => by simpa using h5' (-s) h
    rcases mul_eq_zero.1 e1 with e1 | e1 <;> rcases mul_eq_zero.1 e2 with e2 | e2
    · have := congrArg (eval s) hb'
      simp [e1, e2] at this
    · have := k1 e1; have := k3 e2; linarith
    · have := h5 s e1; have := k2 e2; linarith
    · have := h5 s e1; have := k3 e2; linarith

theorem hasPolynomialFactorisation_iL_add (hg : DirichletAnalysis.GammaRealInverseBound) (𝕜 : Type) [RCLike 𝕜] (i : ℤ) (z : ℂ) : HasPolynomialFactorisation fun s => iL 𝕜 (i, s + z) := by
  unfold iL
  by_cases h : dd 𝕜 = 1
  · simp only [h, if_true]
    simpa [add_assoc] using lt_gam hg (z + wt 𝕜 i)
  · simp only [h, if_false, ← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    simpa [add_assoc] using lt_mul _ _ (lt_gam hg (z + (wt 𝕜 i : ℂ) / 2)) (lt_gam hg (z + ((wt 𝕜 i : ℂ) / 2 + 1)))

theorem main : DirichletAnalysis.GammaRealInverseBound → St_red := by
  intro hg 𝕜 _ L
  have hF := lt_prod L (fun x s => iL 𝕜 (x.1, s + x.2)) (fun x => hasPolynomialFactorisation_iL_add hg 𝕜 x.1 x.2)
  have hG := lt_prod L (fun x s => I ^ (-(wt 𝕜 x.1 : ℤ)) * iL 𝕜 (-x.1, s + (1 - x.2)))
    (fun x => lt_mul _ _ (lt_const _ (zpow_ne_zero _ I_ne_zero)) (hasPolynomialFactorisation_iL_add hg 𝕜 (-x.1) (1 - x.2)))
  obtain ⟨q, l, l', h1, h2, h3, h4, h5⟩ := comb _ _ hF hG
  refine ⟨q, l, l', h1, h2, h3, fun s => ⟨(h4 s).1, ?_⟩, h5⟩
  rw [← (h4 s).2]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  have : 1 - (s + x.2) = -s + (1 - x.2) := by ring
  simp only [iR, this]

end GeneralLinearForms.Proofs₂.GammaFactorReduction
