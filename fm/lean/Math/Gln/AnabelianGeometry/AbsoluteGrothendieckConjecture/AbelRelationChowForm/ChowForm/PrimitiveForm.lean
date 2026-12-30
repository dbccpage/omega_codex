import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.DivisionLemma
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section

theorem ne_zero_of_substFirstVars_eq_prod {R CC : Type} [Field R] [Field CC] [Algebra R CC] {n δ : ℕ} (θ : Fin n → CC)
    (Y : Fin δ → Fin n → CC) (hY : ∀ i, Y i ≠ 0) (c : CC) (hc : c ≠ 0)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (hCh : substFirstVars Ch θ = C c * ∏ i, pointLinearForm (Y i)) : Ch ≠ 0 := by
  rintro rfl
  have : substFirstVars (0 : MvPolynomial (Fin n ⊕ Fin n) R) θ = 0 := by simp [substFirstVars]
  rw [this] at hCh
  exact mul_ne_zero (by rwa [Ne, C_eq_zero]) (prod_lin_ne_zero Y hY) hCh.symm

theorem exists_primitive_form_eq_prod {R CC : Type} [Field R] [Field CC] [Algebra R CC] {n δ : ℕ} (θ : Fin n → CC)
    (hθ : AlgebraicIndependent R θ) (Y : Fin δ → Fin n → CC) (hY : ∀ i, Y i ≠ 0) :
    ∀ (k : ℕ) (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (c : CC), Ch.totalDegree = k → c ≠ 0 →
      substFirstVars Ch θ = C c * ∏ i, pointLinearForm (Y i) →
      ∃ (Ch' : MvPolynomial (Fin n ⊕ Fin n) R) (c' : CC), c' ≠ 0 ∧ substFirstVars Ch' θ = C c' * ∏ i, pointLinearForm (Y i) ∧
        ∀ f : MvPolynomial (Fin n) R, rename Sum.inl f ∣ Ch' → IsUnit f := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro Ch c hk hc hCh
  by_cases hp : ∀ f : MvPolynomial (Fin n) R, rename Sum.inl f ∣ Ch → IsUnit f
  · exact ⟨Ch, c, hc, hCh, hp⟩
  push Not at hp
  obtain ⟨f, ⟨Ch1, hf⟩, hfu⟩ := hp
  have hCh0 := ne_zero_of_substFirstVars_eq_prod θ Y hY c hc Ch hCh
  have hf0 : f ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hf; exact hCh0 hf
  have h10 : Ch1 ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hCh0 hf
  have hfd : 0 < (rename (Sum.inl : Fin n → Fin n ⊕ Fin n) f).totalDegree := by
    rcases Nat.eq_zero_or_pos (rename (Sum.inl : Fin n → Fin n ⊕ Fin n) f).totalDegree with h | h
    · exfalso; rw [totalDegree_eq_zero_iff_eq_C] at h
      have h3 := congrArg iteratedPolynomialEquiv h
      rw [E_rename_inl, iteratedPolynomialEquiv_C, C_inj] at h3
      apply hfu; rw [h3]
      exact (isUnit_iff_ne_zero.mpr (fun h0 => hf0 (by rw [h3, h0, C_0]))).map C
    · exact h
  have hr0 : rename (Sum.inl : Fin n → Fin n ⊕ Fin n) f ≠ 0 := fun h0 => by rw [h0, zero_mul] at hf; exact hCh0 hf
  have hdeg := totalDegree_mul_of_isDomain hr0 h10
  rw [← hf] at hdeg
  have hfθ : aeval θ f ≠ 0 := fun h0 => hf0 (hθ (by rw [h0, map_zero]))
  refine ih Ch1.totalDegree (by omega) Ch1 (c / aeval θ f) rfl (div_ne_zero hc hfθ) ?_
  have e1 : substFirstVars Ch θ = C (aeval θ f) * substFirstVars Ch1 θ := by
    rw [hf, show substFirstVars (rename Sum.inl f * Ch1) θ = substFirstVars (rename Sum.inl f) θ * substFirstVars Ch1 θ by simp [substFirstVars],
      at_rename_inl]
  have h2 : (C (aeval θ f) : MvPolynomial (Fin n) CC) * C (aeval θ f)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hfθ, C_1]
  calc substFirstVars Ch1 θ = C (aeval θ f)⁻¹ * (C (aeval θ f) * substFirstVars Ch1 θ) := by
        rw [← mul_assoc, mul_comm (C _⁻¹), h2, one_mul]
    _ = _ := by rw [← e1, hCh, div_eq_mul_inv, C_mul]; ring

theorem rename_swap_eq_C_mul_chowForm {R CC : Type} [Field R] [Field CC] [IsAlgClosed CC] [Algebra R CC] {n δ : ℕ}
    (θ : Fin n → CC) (hθ : AlgebraicIndependent R θ) (Y : Fin δ → Fin n → CC) (hY : ∀ i, Y i ≠ 0)
    (hd : ∀ (i i' : Fin δ) (la : CC), Y i = la • Y i' → i = i') (c : CC) (hc : c ≠ 0)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (hCh : substFirstVars Ch θ = C c * ∏ i, pointLinearForm (Y i))
    (hprim : ∀ f : MvPolynomial (Fin n) R, rename Sum.inl f ∣ Ch → IsUnit f)
    (hsw : ∀ i, ∀ w : Fin n → CC, ∑ j, w j * Y i j = 0 → eval w (substFirstVars (rename Sum.swap Ch) θ) = 0) :
    ∃ c0 : R, c0 ≠ 0 ∧ rename Sum.swap Ch = C c0 * Ch := by
  obtain ⟨e, he⟩ := chowForm_dvd_of_vanishes θ hθ Y hY hd c hc Ch hCh hprim _ hsw
  have hCh0 := ne_zero_of_substFirstVars_eq_prod θ Y hY c hc Ch hCh
  have hs0 : rename Sum.swap Ch ≠ 0 := by
    intro h0; apply hCh0; apply rename_injective _ Sum.swap_leftInverse.injective; rw [h0, map_zero]
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hs0 he
  have hdeg := totalDegree_mul_of_isDomain hCh0 he0
  have hr : (rename Sum.swap Ch).totalDegree = Ch.totalDegree := by
    simpa using totalDegree_renameEquiv (R := R) (Equiv.sumComm (Fin n) (Fin n)) Ch
  rw [← he, hr] at hdeg
  have h2 : e.totalDegree = 0 := by omega
  rw [CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨coeff 0 e, fun h0 => he0 (by rw [h2, h0, C_0]), ?_⟩
  rw [he, mul_comm]; exact congrArg (· * Ch) h2

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
