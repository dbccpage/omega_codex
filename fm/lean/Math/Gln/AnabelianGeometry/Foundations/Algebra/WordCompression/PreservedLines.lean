import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.BasisOnLines
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.AlphaGammaOnLines
import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2Generation.UnipotentsFromCommutator
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.RingGenerator

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem toLin_reindex_swap_upper_eq_lower {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : Module.Basis (Fin 2) R M) (b : R) :
    Matrix.toLin (B.reindex (Equiv.swap 0 1)) (B.reindex (Equiv.swap 0 1)) !![1, b; 0, 1] =
      Matrix.toLin B B !![1, 0; b, 1] := by
  apply (B.reindex (Equiv.swap 0 1)).ext
  intro i
  rw [Matrix.toLin_self]
  simp only [Module.Basis.reindex_apply]
  rw [Matrix.toLin_self]
  fin_cases i <;> simp [Fin.sum_univ_two] <;> abel

variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) =
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)

theorem replicate_beta_mem_gapLetters : ∀ d ∈ List.replicate N (LetterBeta X h3), d ∈ GapLetters X := by
  intro d hd; rw [List.eq_of_mem_replicate hd]; exact letterBeta_mem X h3

include hX hA hN1 hN hE in
theorem psiIterate_wordCompression_singleton (d : SiV X) (y : WordImageLattice X om j (List.replicate N (LetterBeta X h3))) :
    PsiIterate X om j (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [d] y) =
      TVk X om 1 d (PsiIterate X om j y) := by
  have hu : List.replicate N (LetterBeta X h3) ≠ [] := by simp; omega
  rw [psiIterate_wordCompression X om hA j _ hX hu hE (map_replicate_letterBeta_level_one_eq_spanXXSq X hX om h3 N hN1 hN)
    (fun z hz => by rw [polyWordOperator_rep]; exact betaLetter_pow_fixes_span_X_X_sq X hX om h3 N hN z hz), polyWordOperator_single]

include hX in
theorem X_sub_C_pow_dvd_wordCompression_singleton (d : SiV X) (hd : (d 2).val = qq X - 1)
    (y : WordImageLattice X om j (List.replicate N (LetterBeta X h3)))
    (hy : ∃ Q, (y : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C (cK X om (j + 1))) ^ (qq X ^ j) * Q) :
    ∃ Q, (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [d] y : (BaseWittLevelRing X om (j + 1))[X]) =
      (Polynomial.X - C (cK X om (j + 1))) ^ (qq X ^ j) * Q := by
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
  have hb2 : ∀ d ∈ List.replicate N (LetterBeta X h3), (d 2).val = qq X - 1 := by
    intro d hd; rw [List.eq_of_mem_replicate hd]; exact d2
  obtain ⟨Q, hQ⟩ := hy
  rw [coe_wordCompression_apply, hQ, polyWordOperator_single]
  have e := letterOperator_X_sub_C_pow_mul X hX om d hd (j + 1) Q
  rw [Nat.add_sub_cancel] at e
  rw [e]
  obtain ⟨Q', hQ'⟩ := polyWordOperator_c X hX om (j + 1) _ hb2
    (contract (qq X) ((Polynomial.X ^ (d 0).val * (Polynomial.X - 1) ^ (d 1).val) ^ (qq X ^ j) * Q))
  rw [Nat.add_sub_cancel] at hQ'
  exact ⟨Q', hQ'⟩

include hX in
theorem X_sub_one_pow_dvd_wordCompression_singleton (d : SiV X) (hd : (d 1).val = qq X - 1)
    (y : WordImageLattice X om j (List.replicate N (LetterBeta X h3)))
    (hy : ∃ Q, (y : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C 1) ^ (qq X ^ j) * Q) :
    ∃ Q, (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [d] y : (BaseWittLevelRing X om (j + 1))[X]) =
      (Polynomial.X - C 1) ^ (qq X ^ j) * Q := by
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
  have hb1 : ∀ d ∈ List.replicate N (LetterBeta X h3), (d 1).val = qq X - 1 := by
    intro d hd; rw [List.eq_of_mem_replicate hd]; exact d1
  obtain ⟨Q, hQ⟩ := hy
  rw [coe_wordCompression_apply, hQ, polyWordOperator_single]
  have e := letterOperator_X_sub_one_pow_mul X hX om d hd (j + 1) Q
  rw [Nat.add_sub_cancel] at e
  rw [e]
  obtain ⟨Q', hQ'⟩ := polyWordOperator_one X hX om (j + 1) _ hb1
    (contract (qq X) ((Polynomial.X ^ (d 0).val * (Polynomial.X - C (cK X om (j + 1))) ^ (d 2).val) ^ (qq X ^ j) * Q))
  rw [Nat.add_sub_cancel] at hQ'
  exact ⟨Q', hQ'⟩

end Hzk
end G
end PadicSections
