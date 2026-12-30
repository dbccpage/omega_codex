import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.GaussBound

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Field
variable {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ}

theorem eval_chAt (Ch : BigradedPolynomial p n) (t w : Fin n → Ω) :
    MvPolynomial.eval w (polynomialInSecondVariables p Ch t) = MvPolynomial.aeval (Sum.elim t w) Ch := by
  unfold polynomialInSecondVariables
  induction Ch using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => cases i <;> simp [hf]

theorem eval_linProd {δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) (w : Fin n → Ω) :
    MvPolynomial.eval w (linProd c y) = c * ∏ i, ∑ j, y i j * w j := by
  simp [linProd, map_prod]

theorem aeval_sum_elim_swap (Ch : BigradedPolynomial p n) (c0 : ℂ_[p]) (h : MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch)
    (t w : Fin n → Ω) :
    MvPolynomial.aeval (Sum.elim w t) Ch = algebraMap ℂ_[p] Ω c0 * MvPolynomial.aeval (Sum.elim t w) Ch := by
  have h1 := congrArg (MvPolynomial.aeval (Sum.elim t w)) h
  rw [MvPolynomial.aeval_rename, map_mul, MvPolynomial.aeval_C] at h1
  have h2 : (Sum.elim t w ∘ Sum.swap : Fin n ⊕ Fin n → Ω) = Sum.elim w t := by
    funext x; cases x <;> rfl
  rw [h2] at h1; exact h1

theorem chowForm_aeval_add_smul_right {δ : ℕ} {Ch : BigradedPolynomial p n} (hF : SplitsOnHyperplanes p Ω δ Ch) (t w : Fin n → Ω) (s : Ω) :
    MvPolynomial.aeval (Sum.elim t (w + s • t)) Ch = MvPolynomial.aeval (Sum.elim t w) Ch := by
  rw [← eval_chAt, ← eval_chAt]
  by_cases h : polynomialInSecondVariables p Ch t = 0
  · simp [h]
  obtain ⟨c, y, hcy, hy⟩ := hF.2.2.2 t h
  rw [hcy, eval_linProd, eval_linProd]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h0 : ∑ j, t j * y i j = 0 := (hy i).1
  calc ∑ j, y i j * (w + s • t) j = ∑ j, y i j * w j + s * ∑ j, t j * y i j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, y i j * w j := by rw [h0, mul_zero, add_zero]

theorem chowForm_aeval_sub_smul_left {δ : ℕ} {Ch : BigradedPolynomial p n} (hF : SplitsOnHyperplanes p Ω δ Ch) (t u : Fin n → Ω) (T : Ω) :
    MvPolynomial.aeval (Sum.elim (t - T • u) u) Ch = MvPolynomial.aeval (Sum.elim t u) Ch := by
  obtain ⟨c0, hc0, hsw⟩ := hF.2.2.1
  have hc0' : algebraMap ℂ_[p] Ω c0 ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective]; exact hc0
  refine mul_left_cancel₀ hc0' ?_
  rw [← aeval_sum_elim_swap Ch c0 hsw, ← aeval_sum_elim_swap Ch c0 hsw]
  have : t - T • u = t + (-T) • u := by rw [neg_smul, sub_eq_add_neg]
  rw [this, chowForm_aeval_add_smul_right hF u t (-T)]

theorem supp_of_supp_smul {Ch : BigradedPolynomial p n} {y : Fin n → Ω} {la : Ω} (h : Supp p Ch (la • y)) :
    Supp p Ch y := by
  intro t w ht hw
  refine h t w ?_ ?_
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, t i * (la * y i) = la * ∑ i, t i * y i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, ht, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, w i * (la * y i) = la * ∑ i, w i * y i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hw, mul_zero]

theorem ap_smul_right (v : Fin n → ℂ_[p]) (y : Fin n → Ω) (la : Ω) : ap p v (la • y) = la * ap p v y := by
  simp only [ap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ap_algebraMap (v y : Fin n → ℂ_[p]) :
    ap p v (fun i => algebraMap ℂ_[p] Ω (y i)) = algebraMap ℂ_[p] Ω (ap p v y) := by
  simp [ap, map_sum]

end Field

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
