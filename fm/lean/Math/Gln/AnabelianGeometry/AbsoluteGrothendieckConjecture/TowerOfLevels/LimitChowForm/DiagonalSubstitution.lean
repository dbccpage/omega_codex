import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Exponents
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def diagonalSubstitution (u : Fin n → ℂ_[p]) : BigradedPolynomial p n →ₐ[ℂ_[p]] BigradedPolynomial p n :=
  MvPolynomial.aeval fun v => MvPolynomial.C (u (Sum.elim id id v)) * MvPolynomial.X v

theorem aeval_diagonalSubstitution (u : Fin n → ℂ_[p]) (P : BigradedPolynomial p n) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (t w : Fin n → Ω) : MvPolynomial.aeval (Sum.elim t w) (diagonalSubstitution u P) =
      MvPolynomial.aeval (Sum.elim (fun j => algebraMap ℂ_[p] Ω (u j) * t j)
        (fun j => algebraMap ℂ_[p] Ω (u j) * w j)) P := by
  rw [diagonalSubstitution, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext v
  rcases v with j | j <;> simp

theorem supp_diagonalSubstitution_iff (u : Fin n → ℂ_[p]) (hu : ∀ j, u j ≠ 0) (P : BigradedPolynomial p n) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (y : Fin n → Ω) : Supp p (diagonalSubstitution u P) y ↔ Supp p P fun j => y j / algebraMap ℂ_[p] Ω (u j) := by
  have hu' : ∀ j, algebraMap ℂ_[p] Ω (u j) ≠ 0 := fun j => by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective]; exact hu j
  constructor
  · intro h t w ht hw
    have e1 : ∀ j, algebraMap ℂ_[p] Ω (u j) * (t j / algebraMap ℂ_[p] Ω (u j)) = t j := fun j => by
      field_simp [hu' j]
    have e2 : ∀ j, algebraMap ℂ_[p] Ω (u j) * (w j / algebraMap ℂ_[p] Ω (u j)) = w j := fun j => by
      field_simp [hu' j]
    have := h (fun j => t j / algebraMap ℂ_[p] Ω (u j)) (fun j => w j / algebraMap ℂ_[p] Ω (u j))
      (by rw [← ht]; exact Finset.sum_congr rfl fun j _ => by field_simp [hu' j])
      (by rw [← hw]; exact Finset.sum_congr rfl fun j _ => by field_simp [hu' j])
    rw [aeval_diagonalSubstitution] at this
    simpa only [e1, e2] using this
  · intro h t w ht hw
    rw [aeval_diagonalSubstitution]
    exact h _ _ (by rw [← ht]; exact Finset.sum_congr rfl fun j _ => by field_simp [hu' j])
      (by rw [← hw]; exact Finset.sum_congr rfl fun j _ => by field_simp [hu' j])

theorem diagonalSubstitution_comp (a b : Fin n → ℂ_[p]) : (diagonalSubstitution a).comp (diagonalSubstitution b) = diagonalSubstitution (a * b) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  simp [diagonalSubstitution, mul_comm, mul_left_comm]

theorem diagonalSubstitution_one : diagonalSubstitution (1 : Fin n → ℂ_[p]) = AlgHom.id ℂ_[p] (BigradedPolynomial p n) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  simp [diagonalSubstitution]

theorem diagonalSubstitution_inv_apply (u : Fin n → ℂ_[p]) (hu : ∀ j, u j ≠ 0) (P : BigradedPolynomial p n) : diagonalSubstitution u⁻¹ (diagonalSubstitution u P) = P := by
  rw [← AlgHom.comp_apply, diagonalSubstitution_comp]
  have : u⁻¹ * u = 1 := funext fun j => by simp [hu j]
  rw [this, diagonalSubstitution_one, AlgHom.id_apply]

theorem yy_sub_coeff (u : Fin n → ℂ_[p]) (P : BigradedPolynomial p n) (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    (diagonalSubstitution u P).coeff d = (d.prod fun v k => u (Sum.elim id id v) ^ k) * P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have : diagonalSubstitution u (MvPolynomial.monomial m a) =
        MvPolynomial.monomial m ((m.prod fun v k => u (Sum.elim id id v) ^ k) * a) := by
      rw [diagonalSubstitution, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.C_mul]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow, MvPolynomial.algebraMap_eq]
      rw [map_finsuppProd]
      ring
    rw [this, CompatibilityTheory.MvPolynomial.coeff_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add P Q hP hQ => simp [CompatibilityTheory.MvPolynomial.coeff_add, hP, hQ, mul_add]

theorem rename_swap_comp_diagonalSubstitution (u : Fin n → ℂ_[p]) :
    (MvPolynomial.rename Sum.swap).comp (diagonalSubstitution u) = (diagonalSubstitution u).comp (MvPolynomial.rename (R := ℂ_[p]) Sum.swap) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rcases v with j | j <;> simp [diagonalSubstitution]

theorem chAt_diagonalSubstitution (u : Fin n → ℂ_[p]) (P : BigradedPolynomial p n) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (t : Fin n → Ω) :
    polynomialInSecondVariables p (diagonalSubstitution u P) t = MvPolynomial.aeval (R := Ω)
      (fun j => MvPolynomial.C (algebraMap ℂ_[p] Ω (u j)) * MvPolynomial.X j)
      (polynomialInSecondVariables p P fun j => algebraMap ℂ_[p] Ω (u j) * t j) := by
  have h : (MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (t j)) MvPolynomial.X)).comp (diagonalSubstitution u) =
      ((MvPolynomial.aeval (R := Ω) (fun j => MvPolynomial.C (algebraMap ℂ_[p] Ω (u j)) *
        MvPolynomial.X j)).restrictScalars ℂ_[p]).comp
        (MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (algebraMap ℂ_[p] Ω (u j) * t j))
          MvPolynomial.X)) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rcases v with j | j <;> simp [diagonalSubstitution, MvPolynomial.algebraMap_apply]
  exact DFunLike.congr_fun h P

theorem splitsOnHyperplanes_diagonalSubstitution (u : Fin n → ℂ_[p]) (hu : ∀ j, u j ≠ 0) (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (δ : ℕ)
    (P : BigradedPolynomial p n) (h : SplitsOnHyperplanes p Ω δ P) : SplitsOnHyperplanes p Ω δ (diagonalSubstitution u P) := by
  have hu' : ∀ j, algebraMap ℂ_[p] Ω (u j) ≠ 0 := fun j => by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective]; exact hu j
  refine ⟨fun h0 => h.1 (by rw [← diagonalSubstitution_inv_apply u hu P, h0, map_zero]), fun d hd => h.2.1 ?_, ?_, ?_⟩
  · (first | (unfold MvPolynomial.coeff at *; (rw [yy_sub_coeff] at hd)) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [yy_sub_coeff] at hd)) | ((first | rewrite [yy_sub_coeff] at hd | (unfold MvPolynomial.coeff at hd; rewrite [yy_sub_coeff] at hd) | ((repeat rewrite [← MvPolynomial.coeff] at hd); rewrite [yy_sub_coeff] at hd) | (have hh_ := yy_sub_coeff; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hd); rewrite [hh_] at hd; clear hh_) | (have hh_ := @yy_sub_coeff; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hd); rewrite [hh_] at hd; clear hh_) | erw [yy_sub_coeff] at hd | simp only [yy_sub_coeff] at hd | skip); (try with_reducible rfl)))
    exact right_ne_zero_of_mul hd
  · obtain ⟨c0, hc0, hsw⟩ := h.2.2.1
    refine ⟨c0, hc0, ?_⟩
    have e := DFunLike.congr_fun (rename_swap_comp_diagonalSubstitution u) P
    simp only [AlgHom.comp_apply] at e
    rw [e, hsw, map_mul]
    simp [diagonalSubstitution]
  · intro t ht
    rw [chAt_diagonalSubstitution] at ht ⊢
    have hne : polynomialInSecondVariables p P (fun j => algebraMap ℂ_[p] Ω (u j) * t j) ≠ 0 := fun h0 => ht (by rw [h0, map_zero])
    obtain ⟨c, y, hcy, hy⟩ := h.2.2.2 _ hne
    refine ⟨c, fun i j => y i j * algebraMap ℂ_[p] Ω (u j), ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [hcy]
      simp [linProd, map_prod, map_sum, mul_assoc, mul_left_comm]
    · rw [← (hy i).1]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [supp_diagonalSubstitution_iff u hu P]
      convert (hy i).2 using 1
      funext j
      field_simp [hu' j]

end
end AbsoluteGrothendieck.W77.LimitChowForm
