import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem e2_comm_of_bi {D J : Type} [Field D] {r : ℕ} {F : MvPolynomial (J ⊕ J) D} (h : IsSymmetricBihomogeneous r F) (a b : J → D) :
    e2 F a b = e2 F b a := by
  have h1 := h.2.2
  unfold e2
  conv_lhs => rw [← h1]
  rw [MvPolynomial.eval_rename]
  congr 2
  funext s
  cases s <;> rfl

theorem eval_eq_e2_inl_inr {D J : Type} [Field D] (F : MvPolynomial (J ⊕ J) D) (x : J ⊕ J → D) :
    MvPolynomial.eval x F = e2 F (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  unfold e2
  rw [Sum.elim_comp_inl_inr]

theorem unq_holds₂ : FormUniquenessStatement := by
  intro D J _ _ r F F' hF hF' H
  obtain ⟨a0, b0, h0⟩ : ∃ a0 b0, e2 F' a0 b0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hF'.1
    apply MvPolynomial.funext
    intro x
    rw [eval_eq_e2_inl_inr, hc, map_zero]
  set c := e2 F a0 b0 / e2 F' a0 b0 with hc
  have h1 : ∀ b, e2 F b a0 = c * e2 F' b a0 := by
    intro b
    rw [e2_comm_of_bi hF b, e2_comm_of_bi hF' b, hc]
    field_simp
    rw [H a0 b b0]
  let G : MvPolynomial (J ⊕ J) D :=
    MvPolynomial.bind₁ (Sum.elim (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.C ∘ a0)) F'
  have hG : ∀ x, MvPolynomial.eval x G = e2 F' (x ∘ Sum.inl) a0 := by
    intro x
    have := MvPolynomial.aeval_bind₁ (R := D) x
      (Sum.elim (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.C ∘ a0)) F'
    simp only [MvPolynomial.aeval_eq_eval] at this
    unfold e2
    refine this.trans ?_
    congr 2
    funext s
    cases s <;> simp
  have hG0 : G ≠ 0 := by
    intro h
    have := hG (Sum.elim b0 b0)
    rw [h, map_zero, Sum.elim_comp_inl, e2_comm_of_bi hF'] at this
    exact h0 this.symm
  have hE : F = c • F' := by
    apply mul_right_cancel₀ hG0
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_mul, MvPolynomial.smul_eval, hG, eval_eq_e2_inl_inr F, eval_eq_e2_inl_inr F', H, h1]
    ring
  refine ⟨c, ?_, hE⟩
  intro h
  apply hF.1
  rw [hE, h, zero_smul]

end ProPGrothendieck.NodalCurveReduction
