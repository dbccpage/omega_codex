import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.InverseGenerates

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) =
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)

theorem repr_smul_basis_self {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : Module.Basis (Fin 2) R M)
    (r : R) (i : Fin 2) : B.repr (r • B i) i = r := by
  simp

variable (B : Module.Basis (Fin 2) (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j (List.replicate N (LetterBeta X h3))))
  (hB0 : PsiIterate X om j (B 0) = Polynomial.X * (Polynomial.X - C (cK X om 1)))
  (hB1 : PsiIterate X om j (B 1) = Polynomial.X * (Polynomial.X - C 1))
  (hBc : ∃ Q, (B 0 : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C (cK X om (j + 1))) ^ (qq X ^ j) * Q)
  (hB1' : ∃ Q, (B 1 : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C 1) ^ (qq X ^ j) * Q)
  (lineC : ∀ y : WordImageLattice X om j (List.replicate N (LetterBeta X h3)),
      (∃ Q, (y : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C (cK X om (j + 1))) ^ (qq X ^ j) * Q) →
      ∃ r : BaseWittLevelRing X om (j + 1), y = r • B 0)
  (line1 : ∀ y : WordImageLattice X om j (List.replicate N (LetterBeta X h3)),
      (∃ Q, (y : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C 1) ^ (qq X ^ j) * Q) →
      ∃ r : BaseWittLevelRing X om (j + 1), y = r • B 1)

include hX hA hN1 hN hE hB0 hB1 hBc lineC in
theorem wordCompression_letterAlpha_basis_zero : ∃ r : BaseWittLevelRing X om (j + 1), WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 0) = r • B 0 ∧ QuotPowReduction (W0 X om) (p : W0 X om) j r = -1 := by
  have coord := quotPowReduction_repr_eq X hX om hA j _ B hB0 hB1
  have dnC := psiIterate_wordCompression_singleton X hX om h3 hA j N hN1 hN hE
  have hd : (LetterAlpha X h3 2).val = qq X - 1 := by
    unfold LetterAlpha; exact (letterOfDigits_val X h3 _ _ _ _ _ _).2.2
  obtain ⟨r, hr⟩ := lineC _ (X_sub_C_pow_dvd_wordCompression_singleton X hX om h3 hA j N (LetterAlpha X h3) hd (B 0) hBc)
  refine ⟨r, hr, ?_⟩
  have := (coord (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 0)) (-1) (0)
    (by rw [dnC, hB0, (TVk_letterAlpha_on_lines X hX om h3).1]; rw [zero_smul, add_zero, smul_eq_C_mul])).1
  rwa [hr, repr_smul_basis_self] at this

include hX hA hN1 hN hE hB0 hB1 hBc lineC in
theorem wordCompression_letterBeta_basis_zero : ∃ r : BaseWittLevelRing X om (j + 1), WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] (B 0) = r • B 0 ∧ QuotPowReduction (W0 X om) (p : W0 X om) j r = 1 := by
  have coord := quotPowReduction_repr_eq X hX om hA j _ B hB0 hB1
  have dnC := psiIterate_wordCompression_singleton X hX om h3 hA j N hN1 hN hE
  have hd : (LetterBeta X h3 2).val = qq X - 1 := by
    unfold LetterBeta; exact (letterOfDigits_val X h3 _ _ _ _ _ _).2.2
  obtain ⟨r, hr⟩ := lineC _ (X_sub_C_pow_dvd_wordCompression_singleton X hX om h3 hA j N (LetterBeta X h3) hd (B 0) hBc)
  refine ⟨r, hr, ?_⟩
  have := (coord (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] (B 0)) (1) (0)
    (by rw [dnC, hB0, (TVk_letterBeta_on_lines X hX om h3).1]; rw [zero_smul, add_zero, one_smul])).1
  rwa [hr, repr_smul_basis_self] at this

include hX hA hN1 hN hE hB0 hB1 hB1' line1 in
theorem wordCompression_letterBeta_basis_one : ∃ r : BaseWittLevelRing X om (j + 1), WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] (B 1) = r • B 1 ∧ QuotPowReduction (W0 X om) (p : W0 X om) j r = cK X om 1 := by
  have coord := quotPowReduction_repr_eq X hX om hA j _ B hB0 hB1
  have dnC := psiIterate_wordCompression_singleton X hX om h3 hA j N hN1 hN hE
  have hd : (LetterBeta X h3 1).val = qq X - 1 := by
    unfold LetterBeta; exact (letterOfDigits_val X h3 _ _ _ _ _ _).2.1
  obtain ⟨r, hr⟩ := line1 _ (X_sub_one_pow_dvd_wordCompression_singleton X hX om h3 hA j N (LetterBeta X h3) hd (B 1) hB1')
  refine ⟨r, hr, ?_⟩
  have := (coord (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] (B 1)) (0) (cK X om 1)
    (by rw [dnC, hB1, (TVk_letterBeta_on_lines X hX om h3).2]; rw [zero_smul, zero_add, smul_eq_C_mul])).2
  rwa [hr, repr_smul_basis_self] at this

include hX hA hN1 hN hE hB0 hB1 hB1' line1 in
theorem wordCompression_letterGamma_basis_one : ∃ r : BaseWittLevelRing X om (j + 1), WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] (B 1) = r • B 1 ∧ QuotPowReduction (W0 X om) (p : W0 X om) j r = -cK X om 1 := by
  have coord := quotPowReduction_repr_eq X hX om hA j _ B hB0 hB1
  have dnC := psiIterate_wordCompression_singleton X hX om h3 hA j N hN1 hN hE
  have hd : (LetterGamma X h3 1).val = qq X - 1 := by
    unfold LetterGamma; exact (letterOfDigits_val X h3 _ _ _ _ _ _).2.1
  obtain ⟨r, hr⟩ := line1 _ (X_sub_one_pow_dvd_wordCompression_singleton X hX om h3 hA j N (LetterGamma X h3) hd (B 1) hB1')
  refine ⟨r, hr, ?_⟩
  have := (coord (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] (B 1)) (0) (-cK X om 1)
    (by rw [dnC, hB1, (TVk_letterGamma_on_lines X hX om h3).1]; rw [zero_smul, zero_add, smul_eq_C_mul])).2
  rwa [hr, repr_smul_basis_self] at this

include hX hA hN1 hN hE hB0 hB1 in
theorem repr_wordCompression_letterAlpha_basis_one : QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1)) 0) = -1 ∧
    QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1)) 1) = cK X om 1 - 1 := by
  have coord := quotPowReduction_repr_eq X hX om hA j _ B hB0 hB1
  have dnC := psiIterate_wordCompression_singleton X hX om h3 hA j N hN1 hN hE
  exact coord _ (-1) (cK X om 1 - 1) (by rw [dnC, hB1, (TVk_letterAlpha_on_lines X hX om h3).2, smul_eq_C_mul, smul_eq_C_mul])

include hX hA hN1 hN hE hB0 hB1 in
theorem repr_wordCompression_letterGamma_basis_zero : QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] (B 0)) 0) = 1 - cK X om 1 ∧
    QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] (B 0)) 1) = -cK X om 1 := by
  have coord := quotPowReduction_repr_eq X hX om hA j _ B hB0 hB1
  have dnC := psiIterate_wordCompression_singleton X hX om h3 hA j N hN1 hN hE
  exact coord _ (1 - cK X om 1) (-cK X om 1)
    (by rw [dnC, hB0, (TVk_letterGamma_on_lines X hX om h3).2, smul_eq_C_mul, smul_eq_C_mul, add_comm])

end Hzk
end G
end PadicSections
