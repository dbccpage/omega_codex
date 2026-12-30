import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.WordImage
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.LevelOne

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) → PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) = PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)

theorem lineElement_mem_degreeLT (t : W0 X om) :
    (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) *
      (Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) ^ (qq X ^ j) ∈
        Polynomial.degreeLT (BaseWittLevelRing X om (j + 1)) (3 * qq X ^ (j + 1 - 1) + 1) := by
  rw [Polynomial.mem_degreeLT]
  refine (degree_mul_le _ _).trans_lt ?_
  have h1 := degree_pow_le (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) (qq X ^ j)
  have h2 := degree_pow_le (Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) (qq X ^ j)
  have h3' := degree_X_sub_C_le (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)
  have h4 := degree_X_le (R := BaseWittLevelRing X om (j + 1))
  have e1 : ((Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j)).degree ≤ ((qq X ^ j : ℕ) : WithBot ℕ) := by
    refine h1.trans ?_
    calc (qq X ^ j) • (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)).degree ≤ (qq X ^ j) • (1 : WithBot ℕ) := nsmul_le_nsmul_right h3' _
      _ = ((qq X ^ j : ℕ) : WithBot ℕ) := by simp
  have e2 : ((Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) ^ (qq X ^ j)).degree ≤ ((qq X ^ j : ℕ) : WithBot ℕ) := by
    refine h2.trans ?_
    calc (qq X ^ j) • (Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]).degree ≤ (qq X ^ j) • (1 : WithBot ℕ) := nsmul_le_nsmul_right h4 _
      _ = ((qq X ^ j : ℕ) : WithBot ℕ) := by simp
  calc _ ≤ ((qq X ^ j : ℕ) : WithBot ℕ) + ((qq X ^ j : ℕ) : WithBot ℕ) := add_le_add e1 e2
    _ < ((3 * qq X ^ (j + 1 - 1) + 1 : ℕ) : WithBot ℕ) := by
      have : qq X ^ j + qq X ^ j < 3 * qq X ^ (j + 1 - 1) + 1 := by rw [Nat.add_sub_cancel]; omega
      exact_mod_cast this

omit hX in
include hA in
theorem psiIterate_polyWordOperator (u : List (SiV X)) (z : (BaseWittLevelRing X om (j + 1))[X]) :
    PsiIterate X om j (PolyWordOperator X om (j + 1) u z) = PolyWordOperator X om 1 u (PsiIterate X om j z) := by
  have := iteratePsiToLevelOne_twoAdicTraceWeights (TargetPolynomialModel X om) hA j u z
  rw [← psiIterate_eq, ← psiIterate_eq]
  exact this

include hX hA hN1 hN hE in
theorem exists_element_reducing_to_X_mul_X_sub_C (t : W0 X om) (ht : t ^ qq X = t)
    (hLr : Polynomial.X * (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ 1}) t)) ∈ SpanXXSq (BaseWittLevelRing X om 1)) :
    ∃ x ∈ WordImageLattice X om j (List.replicate N (LetterBeta X h3)),
      PsiIterate X om j x = Polynomial.X * (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ 1}) t)) ∧
      x = PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) ((Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) *
        (Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) ^ (qq X ^ j)) := by
  set z := (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) *
        (Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) ^ (qq X ^ j)
  refine ⟨PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) z, ⟨z, lineElement_mem_degreeLT X om j t, rfl⟩, ?_, rfl⟩
  rw [psiIterate_polyWordOperator X om hA j, polyWordOperator_rep, psiIterate_X_sub_C_pow_mul X hX om t ht j, psiIterate_X_pow X hX om j, mul_comm]
  exact betaLetter_pow_fixes_span_X_X_sq X hX om h3 N hN _ hLr

include hX in
theorem cT_pow_qq : cT X om ^ qq X = cT X om := by
  obtain ⟨_, hzq, _⟩ := teichmullerOfParam_pow_eq_and_ne X hX om
  exact Subtype.ext (by simpa [cT] using hzq)

include hX hA hN1 hN hE in
theorem exists_elements_on_two_lines :
    ∃ xc ∈ WordImageLattice X om j (List.replicate N (LetterBeta X h3)), ∃ x1 ∈ WordImageLattice X om j (List.replicate N (LetterBeta X h3)),
      PsiIterate X om j xc = Polynomial.X * (Polynomial.X - C (cK X om 1)) ∧
      PsiIterate X om j x1 = Polynomial.X * (Polynomial.X - C 1) ∧
      (∃ Q, xc = (Polynomial.X - C (cK X om (j + 1))) ^ (qq X ^ j) * Q) ∧
      (∃ Q, x1 = (Polynomial.X - C 1) ^ (qq X ^ j) * Q) := by
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
  have hb2 : ∀ d ∈ List.replicate N (LetterBeta X h3), (d 2).val = qq X - 1 := by
    intro d hd; rw [List.eq_of_mem_replicate hd]; exact d2
  have hb1 : ∀ d ∈ List.replicate N (LetterBeta X h3), (d 1).val = qq X - 1 := by
    intro d hd; rw [List.eq_of_mem_replicate hd]; exact d1
  obtain ⟨xc, hxc, hdc, rfl⟩ := exists_element_reducing_to_X_mul_X_sub_C X hX om h3 hA j N hN1 hN hE (cT X om) (cT_pow_qq X hX om)
    (X_mul_X_sub_C_mem_spanXXSq _)
  obtain ⟨x1, hx1, hd1, rfl⟩ := exists_element_reducing_to_X_mul_X_sub_C X hX om h3 hA j N hN1 hN hE 1 (one_pow _)
    (by rw [map_one]; exact X_mul_X_sub_C_mem_spanXXSq _)
  refine ⟨_, hxc, _, hx1, hdc, by rw [hd1, map_one], ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := polyWordOperator_c X hX om (j + 1) _ hb2 ((Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) ^ (qq X ^ j))
    rw [Nat.add_sub_cancel] at hQ
    exact ⟨Q, hQ⟩
  · obtain ⟨Q, hQ⟩ := polyWordOperator_one X hX om (j + 1) _ hb1 ((Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) ^ (qq X ^ j))
    rw [Nat.add_sub_cancel] at hQ
    refine ⟨Q, ?_⟩
    rw [← hQ, map_one]

end Hzk
end G
end PadicSections
