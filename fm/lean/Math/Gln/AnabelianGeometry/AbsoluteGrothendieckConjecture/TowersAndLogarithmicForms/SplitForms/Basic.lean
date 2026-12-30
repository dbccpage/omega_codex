import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.PencilStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ}

theorem eval_chAt₂ (Ch : BigradedPolynomial p n) (t w : Fin n → Ω) :
    MvPolynomial.eval w (polynomialInSecondVariables p Ch t) = MvPolynomial.aeval (Sum.elim t w) Ch := by
  unfold polynomialInSecondVariables
  induction Ch using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => cases i <;> simp [hf]

theorem eval_linProd₂ {δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) (w : Fin n → Ω) :
    MvPolynomial.eval w (linProd c y) = c * ∏ i, ∑ j, y i j * w j := by
  simp [linProd, map_prod]

theorem ne_zero_of_linProd_ne_zero₂ {δ : ℕ} {c : Ω} {y : Fin δ → Fin n → Ω} (h : linProd c y ≠ 0) : c ≠ 0 ∧ ∀ i, y i ≠ 0 := by
  refine ⟨fun hc => h (by simp [linProd, hc]), fun i hi => h ?_⟩
  simp only [linProd]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

variable {p} in
theorem exists_aeval_swap_eq_mul {Ch : BigradedPolynomial p n} (h : IsSymmetricUpToScalar p Ch) : ∃ c0 : ℂ_[p], c0 ≠ 0 ∧ ∀ t w : Fin n → Ω,
    MvPolynomial.aeval (Sum.elim w t) Ch = algebraMap ℂ_[p] Ω c0 * MvPolynomial.aeval (Sum.elim t w) Ch := by
  obtain ⟨c0, hc0, he⟩ := h
  refine ⟨c0, hc0, fun t w => ?_⟩
  have := congrArg (fun q => MvPolynomial.aeval (R := ℂ_[_]) (Sum.elim t w) q) he
  rw [MvPolynomial.aeval_rename, map_mul, MvPolynomial.aeval_C] at this
  have e : (Sum.elim t w ∘ Sum.swap : Fin n ⊕ Fin n → Ω) = Sum.elim w t := by
    funext i; cases i <;> rfl
  rw [e] at this; exact this

variable {p} in
theorem exists_aeval_bigraded_ne_zero {Ch : BigradedPolynomial p n} (h : Ch ≠ 0) : ∃ t w : Fin n → Ω, MvPolynomial.aeval (Sum.elim t w) Ch ≠ 0 := by
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  have hm : MvPolynomial.map (algebraMap ℂ_[p] Ω) Ch ≠ 0 := by
    intro h0; apply h
    exact MvPolynomial.map_injective _ (algebraMap ℂ_[p] Ω).injective (by rw [h0, map_zero])
  by_contra hc; push Not at hc
  apply hm; apply MvPolynomial.funext; intro x
  rw [map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  have := hc (x ∘ Sum.inl) (x ∘ Sum.inr)
  rwa [Sum.elim_comp_inl_inr] at this

theorem sum_mul_sub_sum_mul_ite {k : Fin n} (g a y' : Fin n → Ω) :
    ∑ j, g j * (y' k * a j - (∑ l, a l * y' l) * if j = k then 1 else 0) =
      y' k * ∑ j, g j * a j - (∑ l, a l * y' l) * g k := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← Finset.mul_sum]; ring

theorem exists_factor_smul_of_vanishing_on_hyperplane [Infinite Ω] {δ : ℕ} {y' : Fin n → Ω} (hy' : y' ≠ 0) (y : Fin δ → Fin n → Ω) (hy : ∀ i, y i ≠ 0)
    (h : ∀ w : Fin n → Ω, ∑ j, w j * y' j = 0 → ∏ i, ∑ j, y i j * w j = 0) : ∃ i, ∃ la : Ω, y' = la • y i := by
  obtain ⟨k, hk⟩ : ∃ k, y' k ≠ 0 := by
    by_contra hc; push Not at hc; exact hy' (funext hc)
  set z : Fin δ → Fin n → Ω := fun i j => y' k * y i j - y i k * y' j with hz
  have hza : ∀ i (a : Fin n → Ω), ∑ j, z i j * a j = y' k * ∑ j, y i j * a j - (∑ l, a l * y' l) * y i k := by
    intro i a
    simp only [hz, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have key : ∀ a : Fin n → Ω, ∏ i, ∑ j, z i j * a j = 0 := by
    intro a
    have hw := h (fun j => y' k * a j - (∑ l, a l * y' l) * if j = k then 1 else 0) (by
      have := sum_mul_sub_sum_mul_ite (k := k) y' a y'
      rw [Finset.sum_congr rfl fun j _ => mul_comm _ (y' j), this]
      rw [Finset.sum_congr rfl fun j _ => mul_comm (y' j) (a j)]; ring)
    rw [← hw]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [hza, sum_mul_sub_sum_mul_ite]
  have hQ : (∏ i, ∑ j, MvPolynomial.C (z i j) * MvPolynomial.X j : MvPolynomial (Fin n) Ω) = 0 := by
    apply MvPolynomial.funext; intro a
    simp [map_prod, key a]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hQ
  have hz0 : ∀ j, z i j = 0 := by
    intro j
    have := congrArg (MvPolynomial.eval (Pi.single j 1)) hi
    simpa [Pi.single_apply] using this
  by_cases hik : y i k = 0
  · exfalso; apply hy i; funext j
    have := hz0 j
    simp only [hz, hik, zero_mul, sub_zero, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 hk
    · exact h1
  · refine ⟨i, y' k / y i k, funext fun j => ?_⟩
    have := hz0 j
    simp only [hz, sub_eq_zero] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
