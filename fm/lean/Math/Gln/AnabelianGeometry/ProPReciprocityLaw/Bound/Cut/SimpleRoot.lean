import Mathlib

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Cut

variable {W R A E : Type} [CommRing R] [CommRing A] [Field E] [CharZero E]

noncomputable def evalAt (P : Polynomial (MvPolynomial W ℤ)) (t : W → R) (y : R) : R :=
  P.eval₂ (aeval t).toRingHom y

theorem map_evalAt (f : R →+* A) (P : Polynomial (MvPolynomial W ℤ)) (t : W → R) (y : R) :
    f (evalAt P t y) = evalAt P (fun a => f (t a)) (f y) := by
  rw [evalAt, evalAt, Polynomial.hom_eval₂]
  congr 1
  exact MvPolynomial.ringHom_ext (fun c => by simp) fun _ => by simp

theorem evalAt_optionEquivLeft (Q : MvPolynomial (Option W) ℤ) (t : W → R) (y : R) :
    evalAt (optionEquivLeft ℤ W Q) t y = aeval (fun o : Option W => o.elim y t) Q := by
  unfold evalAt
  induction Q using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem exists_simple_root {t : W → E} (ht : AlgebraicIndependent ℚ t) {y : E}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) y) :
    ∃ P : Polynomial (MvPolynomial W ℤ), evalAt P t y = 0 ∧ evalAt P.derivative t y ≠ 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hdep : ¬AlgebraicIndependent ℤ fun o : Option W => o.elim y t := fun h =>
    (ht.option_iff_transcendental y).1 (h.extendScalars ℚ) hy
  have hind := algebraicIndependent_iff.1
    (ht.restrictScalars (RingHom.injective_int (algebraMap ℤ ℚ)))
  by_contra! hno
  have hzero (P : Polynomial (MvPolynomial W ℤ)) (hP : evalAt P t y = 0) : P = 0 := by
    induction hn : P.natDegree using Nat.strong_induction_on generalizing P with | _ n ih
    have hdeg : P.natDegree = 0 := by
      by_contra h
      exact h (Polynomial.derivative_eq_zero.1
        (ih _ (hn ▸ Polynomial.natDegree_derivative_lt h) _ (hno P hP) rfl))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hP ⊢
    rw [evalAt, Polynomial.eval₂_C] at hP
    rw [hind _ hP, map_zero]
  exact hdep (algebraicIndependent_iff.2 fun Q hQ => (map_eq_zero_iff _ (AlgEquiv.injective _)).1
    (hzero _ ((evalAt_optionEquivLeft Q t y).trans hQ)))

theorem exists_coordinates_simple_root {n d : ℕ} (x : Fin n → E)
    (hd : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d) :
    ∃ r ≤ d, ∃ t : Fin r → Fin n, ∀ y, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) y →
      ∃ P : Polynomial (MvPolynomial (Fin r) ℤ),
        evalAt P (fun a => x (t a)) y = 0 ∧ evalAt P.derivative (fun a => x (t a)) y ≠ 0 := by
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E).exists_isBasis (Set.range x) (by simp)
  obtain ⟨hind, hsub, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hs
  obtain ⟨r, f, hf, rfl⟩ := ((Set.finite_range x).subset hsub).fin_param
  choose t ht using fun a => hsub ⟨a, rfl⟩
  obtain rfl : (fun a => x (t a)) = f := funext ht
  have hind : AlgebraicIndependent ℚ fun a => x (t a) :=
    (algebraicIndependent_subtype_range hf).1 hind
  refine ⟨r, ?_, t, fun y hy => exists_simple_root hind ?_⟩
  · have h : AlgebraicIndependent ℚ fun a => (⟨x (t a), IntermediateField.subset_adjoin _ _
        ⟨_, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range x)) :=
      .of_comp (IntermediateField.val _) hind
    simpa using h.cardinalMk_le_trdeg.trans hd
  · exact IsAlgebraic.adjoin_of_forall_isAlgebraic (fun a ha => halg a ha.1)
      (IntermediateField.isAlgebraic_adjoin_iff.1 hy)

theorem isAlgebraic_of_mem_adjoin {L : IntermediateField ℚ E} {s : Set E}
    (hs : ∀ y ∈ s, IsAlgebraic L y) {y : E} (hy : y ∈ IntermediateField.adjoin ℚ s) :
    IsAlgebraic L y :=
  mem_algebraicClosure_iff.1 <| (IntermediateField.adjoin_le_iff
    (T := (algebraicClosure L E).restrictScalars ℚ)).2
      (fun a ha => mem_algebraicClosure_iff.2 (hs a ha)) hy

end MainClauses.AnabelianReciprocity.ProP.Bound.Cut
