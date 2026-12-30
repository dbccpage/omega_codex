import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.ProductsOfLinearForms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
noncomputable section
open MvPolynomial AbsoluteGrothendieck.L0

variable (p : ℕ) [Fact p.Prime]

theorem linearProductSpecializes_holds₂ : LinearProductSpecializes p := by
  intro CC _ _ n δ θ c y Ch hθ hy hCh Ω _ _ _ t
  classical
  obtain ⟨V, hV⟩ := exists_valuationSubring_dominating_aeval (k := ℂ_[p]) θ hθ t
  have hj : ∀ i, ∃ j0, y i j0 ≠ 0 ∧ ∀ j, y i j / y i j0 ∈ V := fun i => exists_coord_div_mem_valuationSubring V (y i) (hy i).1
  choose j0 hj0 hjV using hj
  let u : Fin δ → Fin n → CC := fun i j => y i j / y i (j0 i)
  let c' : CC := c * ∏ i, y i (j0 i)
  have hyu : ∀ i j, y i j = y i (j0 i) * u i j := fun i j => (mul_div_cancel₀ _ (hj0 i)).symm
  have hu1 : ∀ i, u i (j0 i) = 1 := fun i => div_self (hj0 i)
  have hlin : polynomialInSecondVariables p Ch θ = linProd c' u := by rw [hCh]; exact linProd_eq_linProd_mul_prod c y _ u hyu
  have hc'V : c' ∈ V := by
    obtain ⟨e, he⟩ := exists_unit_coeff_prod_linearForms V u hjV j0 hu1
    have h1 : coeff e (polynomialInSecondVariables p Ch θ) ∈ V := by
      have h2 := map_chowForm_eval p Ch (X : Fin n → MvPolynomial (Fin n) ℂ_[p]) (aeval θ)
      have e1 : (fun j => aeval θ (X j : MvPolynomial (Fin n) ℂ_[p])) = θ := by
        funext j
        simp only [aeval_X]
      rw [e1] at h2
      rw [← h2, CompatibilityTheory.MvPolynomial.coeff_map]
      exact (hV (coeff e (aeval (Sum.elim (fun j => C (X j)) X) Ch))).1
    rw [hlin, linProd, CompatibilityTheory.MvPolynomial.coeff_C_mul] at h1
    have h3 := (V.valuation_le_one_iff _).mpr h1
    rw [map_mul, he, mul_one] at h3
    exact (V.valuation_le_one_iff _).mp h3
  let x : Option (Fin δ × Fin n) → CC := fun o => o.elim c' (fun ij => u ij.1 ij.2)
  have hx : ∀ o, x o ∈ V := by
    rintro (_ | ⟨i, j⟩)
    · exact hc'V
    · exact hjV i j
  obtain ⟨z, hz⟩ := exists_specialization_valuationRing θ t V hV (Option (Fin δ × Fin n)) x hx
  refine ⟨z none, fun i j => z (some (i, j)), ?_, fun i => ?_⟩
  · let Uc : MvPolynomial (Fin n) (MvPolynomial (Fin n ⊕ Option (Fin δ × Fin n)) ℂ_[p]) :=
      aeval (Sum.elim (fun j => C (X (Sum.inl j))) X) Ch
    let Ul : MvPolynomial (Fin n) (MvPolynomial (Fin n ⊕ Option (Fin δ × Fin n)) ℂ_[p]) :=
      C (X (Sum.inr none)) * ∏ i, ∑ j, C (X (Sum.inr (some (i, j)))) * X j
    have hl : ∀ {Ω' : Type} [Field Ω'] [Algebra ℂ_[p] Ω']
        (φ : MvPolynomial (Fin n ⊕ Option (Fin δ × Fin n)) ℂ_[p] →ₐ[ℂ_[p]] Ω'),
        MvPolynomial.map φ.toRingHom Ul =
          linProd (φ (X (Sum.inr none))) (fun i j => φ (X (Sum.inr (some (i, j))))) := by
      intro Ω' _ _ φ
      simp [Ul, linProd, map_prod, map_sum]
    have hD : MvPolynomial.map (aeval (Sum.elim θ x)).toRingHom (Uc - Ul) = 0 := by
      rw [map_sub, map_chowForm_eval p Ch _ (aeval (Sum.elim θ x)), hl, sub_eq_zero]
      have e1 : (fun j => aeval (Sum.elim θ x) (X (Sum.inl j) : MvPolynomial (Fin n ⊕ _) ℂ_[p])) = θ :=
        funext fun j => by simp
      rw [e1, hlin]
      simp [x]
    have hE : MvPolynomial.map (aeval (Sum.elim t z)).toRingHom (Uc - Ul) = 0 := by
      ext e
      rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero]
      apply hz
      have := congrArg (coeff e) hD
      rwa [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    rw [map_sub, map_chowForm_eval p Ch _ (aeval (Sum.elim t z)), hl, sub_eq_zero] at hE
    have e2 : (fun j => aeval (Sum.elim t z) (X (Sum.inl j) : MvPolynomial (Fin n ⊕ _) ℂ_[p])) = t :=
      funext fun j => by simp
    rw [e2] at hE
    simpa using hE
  · have h1 : z (some (i, j0 i)) = 1 := by
      have := hz (X (Sum.inr (some (i, j0 i))) - 1) (by simp [x, hu1])
      simpa [sub_eq_zero] using this
    refine ⟨fun h => one_ne_zero (h1.symm.trans (congrFun h (j0 i))), ?_, ?_⟩
    · intro kk f hf hf0
      have := hz (rename (fun j => Sum.inr (some (i, j))) f) (by
        rw [aeval_rename]
        have e3 : (Sum.elim θ x ∘ fun j => Sum.inr (some (i, j))) = fun j => (y i (j0 i))⁻¹ * y i j := by
          funext j
          simp [x, u, div_eq_inv_mul]
        rw [e3, aeval_mul_of_isHomogeneous₃ f hf, hf0, mul_zero])
      rw [aeval_rename] at this
      exact this
    · have := hz (∑ j, X (Sum.inl j) * X (Sum.inr (some (i, j)))) (by
        simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
        simp only [x, Option.elim, u, mul_div_assoc', ← Finset.sum_div, (hy i).2, zero_div])
      simpa using this

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
