import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open IntermediateField.algebraAdjoinAdjoin in
theorem exists_mvPolynomial_aeval_pair_eq_zero {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (h : B.IsFunField Ω F)
    (y z : F) : ∃ Q : MvPolynomial (Fin 2) Ω, Q ≠ 0 ∧ MvPolynomial.aeval ![y, z] Q = 0 := by
  obtain ⟨-, ⟨x, -, hx⟩, -⟩ := h
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin Ω ({x} : Set F)) (IntermediateField.adjoin Ω ({x} : Set F)) :=
    IsLocalization.isAlgebraic (R := Algebra.adjoin Ω ({x} : Set F))
      (S := IntermediateField.adjoin Ω ({x} : Set F)) (nonZeroDivisors _)
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin Ω ({x} : Set F)) F := Algebra.IsAlgebraic.trans
    (R := Algebra.adjoin Ω ({x} : Set F)) (S := IntermediateField.adjoin Ω ({x} : Set F)) (A := F)
  have h3 : Algebra.trdeg Ω F ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω ({x} : Set F)
    simpa using this
  by_contra hn
  simp only [not_exists, not_and] at hn
  have hai : AlgebraicIndependent Ω ![y, z] := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    by_contra hQ0
    exact hn Q hQ0 hQ
  have := hai.cardinalMk_le_trdeg
  simp at this
  have h4 := this.trans h3
  norm_num at h4

end PadicSections.G.Mv
