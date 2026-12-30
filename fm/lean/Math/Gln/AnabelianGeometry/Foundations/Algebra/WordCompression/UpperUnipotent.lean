import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.MatrixEntries
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.CommutatorCornerUnit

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

include hX hA hN1 hN hE hB0 hB1 hBc hB1' lineC line1 in
theorem upper_unipotent_mem_gapWordCompressions : ∀ b : BaseWittLevelRing X om (j + 1), Matrix.toLin B B !![1, b; 0, 1] ∈ GapWordCompressions X om hA j (List.replicate N (LetterBeta X h3)) hE (replicate_beta_mem_gapLetters X h3 N) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  haveI : Finite (BaseWittLevelRing X om (j + 1)) := finite_baseWittLevelRing X om hX.2.2.2.1 (j + 1)
  obtain ⟨ra, hra, hra'⟩ := wordCompression_letterAlpha_basis_zero X hX om h3 hA j N hN1 hN hE B hB0 hB1 hBc lineC
  obtain ⟨rb0, hrb0, hrb0'⟩ := wordCompression_letterBeta_basis_zero X hX om h3 hA j N hN1 hN hE B hB0 hB1 hBc lineC
  obtain ⟨rb1, hrb1, hrb1'⟩ := wordCompression_letterBeta_basis_one X hX om h3 hA j N hN1 hN hE B hB0 hB1 hB1' line1
  obtain ⟨hx1, hd1⟩ := repr_wordCompression_letterAlpha_basis_one X hX om h3 hA j N hN1 hN hE B hB0 hB1
  have hα1 := (B.sum_repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1))).symm
  rw [Fin.sum_univ_two] at hα1
  have hu1c : IsUnit (1 - cK X om 1) := by
    have : 1 - cK X om 1 = -(cK X om 1 - 1) := by ring
    rw [this]; exact h.c1u.neg
  have ua := isUnit_of_isUnit_quotPowReduction X om j ra (by rw [hra']; exact isUnit_one.neg)
  have ud := isUnit_of_isUnit_quotPowReduction X om j _ (by rw [hd1]; exact h.c1u)
  have ua' := isUnit_of_isUnit_quotPowReduction X om j rb0 (by rw [hrb0']; exact isUnit_one)
  have ud' := isUnit_of_isUnit_quotPowReduction X om j rb1 (by rw [hrb1']; exact h.cu)
  have hα0' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 0) = ((ua.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • B 0 := by
    rw [IsUnit.unit_spec ua]; exact hra
  have hα1' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1) = B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1)) 0 • B 0 +
      ((ud.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • B 1 := by
    rw [IsUnit.unit_spec ud]; exact hα1
  have hβ0' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] (B 0) = ((ua'.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • B 0 := by
    rw [IsUnit.unit_spec ua']; exact hrb0
  have hβ1' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] (B 1) = (0 : BaseWittLevelRing X om (j + 1)) • B 0 + ((ud'.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • B 1 := by
    rw [IsUnit.unit_spec ud', zero_smul, zero_add]; exact hrb1
  have hρ := closure_unit_mul_inv_eq_top X hX om j ra _ ua ud hra' hd1
  have hnum : IsUnit (QuotPowReduction (W0 X om) (p : W0 X om) j
      (B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1)) 0 * rb1 -
        rb0 * B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1)) 0)) := by
    rw [map_sub, map_mul, map_mul, hx1, hrb1', hrb0']
    have : -1 * cK X om 1 - 1 * -1 = 1 - cK X om 1 := by ring
    rw [this]; exact hu1c
  have ht := isUnit_commutator_corner X om j ra _ rb0 rb1 _ ua ud ua' ud' hnum
  exact upper_unipotent_mem_of_isUnit_commutator B _ (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3]) (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3])
    ⟨[LetterAlpha X h3], by simpa using letterAlpha_mem X h3, rfl⟩ ⟨[LetterBeta X h3], by simpa using letterBeta_mem X h3, rfl⟩
    ua.unit ud.unit ua'.unit ud'.unit
    (B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterAlpha X h3] (B 1)) 0) 0 hα0' hα1' hβ0' hβ1' hρ ht

end Hzk
end G
end PadicSections
