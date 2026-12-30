import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.FormOfPoints

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ}
variable {Ω0 : Type} [Field Ω0] [Algebra ℂ_[p] Ω0]

theorem exists_preimage_root_of_isAlgClosed [IsAlgClosed Ω0] (φ : Ω0 →+* Ω) {g : Polynomial Ω0} (hg : g ≠ 0) {x : Ω}
    (hx : Polynomial.eval₂ φ x g = 0) : ∃ r, φ r = x := by
  have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  rw [← h, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod] at hx
  rcases mul_eq_zero.mp hx with h1 | h1
  · exact absurd ((map_eq_zero_iff φ φ.injective).mp h1) (Polynomial.leadingCoeff_ne_zero.mpr hg)
  · rw [Multiset.map_map] at h1
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Function.comp, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at ha
    exact ⟨a, (sub_eq_zero.mp ha).symm⟩

theorem chAt_algHom_eq_map (φ : Ω0 →ₐ[ℂ_[p]] Ω) (Ch : BigradedPolynomial p n) (t : Fin n → Ω0) :
    polynomialInSecondVariables p Ch (fun i => φ (t i)) = MvPolynomial.map (φ : Ω0 →+* Ω) (polynomialInSecondVariables p Ch t) := by
  unfold polynomialInSecondVariables
  induction Ch using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => cases i <;> simp [hf]

theorem linProd_map (φ : Ω0 →+* Ω) {δ : ℕ} (c : Ω0) (y : Fin δ → Fin n → Ω0) :
    linProd (φ c) (fun i j => φ (y i j)) = MvPolynomial.map φ (linProd c y) := by
  simp [linProd, map_prod]

theorem supp_down (φ : Ω0 →ₐ[ℂ_[p]] Ω) {Ch : BigradedPolynomial p n} {y : Fin n → Ω0} (h : Supp p Ch fun i => φ (y i)) :
    Supp p Ch y := by
  have hφ : Function.Injective φ := φ.toRingHom.injective
  intro t w ht hw
  have := h (fun i => φ (t i)) (fun i => φ (w i)) (by simp only [← map_mul, ← map_sum, ht, map_zero])
    (by simp only [← map_mul, ← map_sum, hw, map_zero])
  have e : (Sum.elim (fun i => φ (t i)) (fun i => φ (w i)) : Fin n ⊕ Fin n → Ω) = fun v => φ (Sum.elim t w v) := by
    funext v; cases v <;> rfl
  have h2 := AlgHom.congr_fun (MvPolynomial.comp_aeval (Sum.elim t w) φ) Ch
  rw [AlgHom.comp_apply] at h2
  rw [e, ← h2] at this
  exact (map_eq_zero_iff φ hφ).mp this

theorem eval_restriction_to_line_eq_eval_map (φ : Ω0 →+* Ω) (f : MvPolynomial (Fin n) Ω0) (u b : Fin n → Ω0) (x : Ω) :
    Polynomial.eval₂ φ x (MvPolynomial.eval₂ Polynomial.C
      (fun l => Polynomial.C (u l) - Polynomial.X * Polynomial.C (b l)) f)
      = MvPolynomial.eval (fun l => φ (u l) - x * φ (b l)) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [MvPolynomial.eval₂_add, Polynomial.eval₂_add, map_add, hf, hg]
  | mul_X f i hf =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hf]

theorem linProd_rescale [Infinite Ω] {δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) (β : Fin δ → Ω) (hβ : ∀ i, β i ≠ 0) :
    linProd c y = linProd (c * ∏ i, β i) (fun i j => (β i)⁻¹ * y i j) := by
  apply MvPolynomial.funext; intro w
  rw [eval_linProd₂, eval_linProd₂, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [hβ i]

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
