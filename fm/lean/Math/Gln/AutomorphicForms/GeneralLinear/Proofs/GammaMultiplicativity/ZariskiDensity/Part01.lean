import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaZariskiDensity

theorem main : IteratedInfiniteSetZariskiDense := by
  intro n
  induction n with
  | zero =>
    intro D hD p hp
    obtain ⟨x, hx⟩ := hD
    have h := hp x hx
    have hC : p = MvPolynomial.C (MvPolynomial.eval x p) := by
      have := MvPolynomial.eq_C_of_isEmpty p
      rw [this]; simp
    rw [hC, h, map_zero]
  | succ n ih =>
    intro D hD p hp
    obtain ⟨D', hD', hinf⟩ := hD
    have hZ := ih D' hD'
    set p' := MvPolynomial.rename (finRotate (n + 1)) p with hp'
    have hev : ∀ (x : Fin n → ℂ) (t : ℂ), MvPolynomial.eval (Fin.snoc x t : Fin (n + 1) → ℂ) p = MvPolynomial.eval (Fin.cons t x : Fin (n + 1) → ℂ) p' := by
      intro x t
      rw [hp', MvPolynomial.eval_rename, Fin.snoc_eq_cons_rotate]
      rfl
    have hz : MvPolynomial.finSuccEquiv ℂ n p' = 0 := by
      ext i : 1
      rw [Polynomial.coeff_zero]
      apply hZ
      intro x hx
      have hpoly : Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℂ n p') = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine (hinf x hx).mono ?_
        intro t ht
        have := hp _ ht
        rw [hev, MvPolynomial.eval_eq_eval_mv_eval'] at this
        exact this
      have := congrArg (fun P => Polynomial.coeff P i) hpoly
      simpa [Polynomial.coeff_map] using this
    have hp0 : p' = 0 := by
      have := congrArg (MvPolynomial.finSuccEquiv ℂ n).symm hz
      simpa using this
    exact MvPolynomial.rename_injective _ (finRotate (n + 1)).injective (by rw [← hp', hp0, map_zero])

end GeneralLinearForms.Proofs₂.GammaZariskiDensity
