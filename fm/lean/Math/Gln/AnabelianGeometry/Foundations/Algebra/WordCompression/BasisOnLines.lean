import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Part02
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Part01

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

include hX hA hN1 hN hE in
theorem exists_basis_wordImageLattice_on_lines :
    ∃ B : Module.Basis (Fin 2) (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j (List.replicate N (LetterBeta X h3))),
      PsiIterate X om j (B 0) = Polynomial.X * (Polynomial.X - C (cK X om 1)) ∧
      PsiIterate X om j (B 1) = Polynomial.X * (Polynomial.X - C 1) ∧
      (∃ Q, (B 0 : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C (cK X om (j + 1))) ^ (qq X ^ j) * Q) ∧
      (∃ Q, (B 1 : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C 1) ^ (qq X ^ j) * Q) ∧
      (∀ y : WordImageLattice X om j (List.replicate N (LetterBeta X h3)),
        (∃ Q, (y : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C (cK X om (j + 1))) ^ (qq X ^ j) * Q) →
        ∃ r : BaseWittLevelRing X om (j + 1), y = r • B 0) ∧
      (∀ y : WordImageLattice X om j (List.replicate N (LetterBeta X h3)),
        (∃ Q, (y : (BaseWittLevelRing X om (j + 1))[X]) = (Polynomial.X - C 1) ^ (qq X ^ j) * Q) →
        ∃ r : BaseWittLevelRing X om (j + 1), y = r • B 1) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  have hS1 := map_replicate_letterBeta_level_one_eq_spanXXSq X hX om h3 N hN1 hN
  have hu : List.replicate N (LetterBeta X h3) ≠ [] := by simp; omega
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
  have hb2 : ∀ d ∈ List.replicate N (LetterBeta X h3), (d 2).val = qq X - 1 := by
    intro d hd; rw [List.eq_of_mem_replicate hd]; exact d2
  have hb1 : ∀ d ∈ List.replicate N (LetterBeta X h3), (d 1).val = qq X - 1 := by
    intro d hd; rw [List.eq_of_mem_replicate hd]; exact d1
  obtain ⟨xc, hxc, x1, hx1, hdc, hd1, ⟨Qc, hQc⟩, ⟨Q1, hQ1⟩⟩ := exists_elements_on_two_lines X hX om h3 hA j N hN1 hN hE
  let v : Fin 2 → WordImageLattice X om j (List.replicate N (LetterBeta X h3)) := ![⟨xc, hxc⟩, ⟨x1, hx1⟩]
  obtain ⟨hli, hsp⟩ := basis_wordImageLattice_of_reduction X hX om hA j _ hu hE hS1 v hdc hd1
  let B := Module.Basis.mk hli (by rw [hsp])
  have hB0 : (B 0 : (BaseWittLevelRing X om (j + 1))[X]) = xc := by simp [B, v]
  have hB1 : (B 1 : (BaseWittLevelRing X om (j + 1))[X]) = x1 := by simp [B, v]
  have hinvC : ∀ Q : (BaseWittLevelRing X om (j + 1))[X], ∃ Q', PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      ((Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) (cT X om))) ^ (qq X ^ j) * Q) =
        (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) (cT X om))) ^ (qq X ^ j) * Q' := by
    intro Q
    obtain ⟨Q', hQ'⟩ := polyWordOperator_c X hX om (j + 1) _ hb2 Q
    rw [Nat.add_sub_cancel] at hQ'
    exact ⟨Q', hQ'⟩
  have hinv1 : ∀ Q : (BaseWittLevelRing X om (j + 1))[X], ∃ Q', PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      ((Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) 1)) ^ (qq X ^ j) * Q) =
        (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) 1)) ^ (qq X ^ j) * Q' := by
    intro Q
    obtain ⟨Q', hQ'⟩ := polyWordOperator_one X hX om (j + 1) _ hb1 Q
    rw [Nat.add_sub_cancel] at hQ'
    rw [map_one]
    exact ⟨Q', hQ'⟩
  refine ⟨B, by rw [hB0]; exact hdc, by rw [hB1]; exact hd1, ⟨Qc, by rw [hB0]; exact hQc⟩,
    ⟨Q1, by rw [hB1]; exact hQ1⟩, ?_, ?_⟩
  · exact exists_smul_of_X_sub_C_pow_dvd_wordImageLattice X hX om hA j _ hu hE hS1 (cT X om) (cT_pow_qq X hX om) h.cu hinvC (B 0)
      ⟨Qc, by rw [hB0]; exact hQc⟩ (by rw [hB0]; exact hdc)
  · intro y hy
    refine exists_smul_of_X_sub_C_pow_dvd_wordImageLattice X hX om hA j _ hu hE hS1 1 (one_pow _) (by rw [map_one]; exact isUnit_one) hinv1 (B 1)
      ⟨Q1, by rw [hB1, map_one]; exact hQ1⟩ (by rw [hB1, map_one]; exact hd1) y ?_
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, by rw [map_one]; exact hQ⟩

end Hzk
end G
end PadicSections
