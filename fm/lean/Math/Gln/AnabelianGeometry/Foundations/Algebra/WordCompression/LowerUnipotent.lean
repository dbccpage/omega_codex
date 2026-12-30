import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.MatrixEntries
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.CommutatorCornerUnit
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.PreservedLines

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

omit hA in
include hX in
theorem isUnit_quotPowReduction_mul_sub_mul (x a b : BaseWittLevelRing X om (j + 1)) (hx : QuotPowReduction (W0 X om) (p : W0 X om) j x = -cK X om 1) (ha : QuotPowReduction (W0 X om) (p : W0 X om) j a = 1)
    (hb : QuotPowReduction (W0 X om) (p : W0 X om) j b = cK X om 1) : IsUnit (QuotPowReduction (W0 X om) (p : W0 X om) j (x * a - b * x)) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  rw [map_sub, map_mul, map_mul, hx, ha, hb]
  have : -cK X om 1 * 1 - cK X om 1 * -cK X om 1 = cK X om 1 * (cK X om 1 - 1) := by ring
  rw [this]; exact h.cu.mul h.c1u

set_option maxHeartbeats 800000 in
include hX hA hN1 hN hE hB0 hB1 hBc hB1' lineC line1 in
theorem lower_unipotent_mem_gapWordCompressions : ∀ b : BaseWittLevelRing X om (j + 1), Matrix.toLin B B !![1, 0; b, 1] ∈ GapWordCompressions X om hA j (List.replicate N (LetterBeta X h3)) hE (replicate_beta_mem_gapLetters X h3 N) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  haveI : Finite (BaseWittLevelRing X om (j + 1)) := finite_baseWittLevelRing X om hX.2.2.2.1 (j + 1)
  obtain ⟨rb0, hrb0, hrb0'⟩ := wordCompression_letterBeta_basis_zero X hX om h3 hA j N hN1 hN hE B hB0 hB1 hBc lineC
  obtain ⟨rb1, hrb1, hrb1'⟩ := wordCompression_letterBeta_basis_one X hX om h3 hA j N hN1 hN hE B hB0 hB1 hB1' line1
  obtain ⟨rg, hrg, hrg'⟩ := wordCompression_letterGamma_basis_one X hX om h3 hA j N hN1 hN hE B hB0 hB1 hB1' line1
  obtain ⟨hy0, hy1⟩ := repr_wordCompression_letterGamma_basis_zero X hX om h3 hA j N hN1 hN hE B hB0 hB1
  have hγ1 := (B.sum_repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] (B 0))).symm
  rw [Fin.sum_univ_two] at hγ1
  have hu1c : IsUnit (1 - cK X om 1) := by
    have : 1 - cK X om 1 = -(cK X om 1 - 1) := by ring
    rw [this]; exact h.c1u.neg
  have ug := isUnit_of_isUnit_quotPowReduction X om j rg (by rw [hrg']; exact h.cu.neg)
  have ug0 := isUnit_of_isUnit_quotPowReduction X om j _ (by rw [hy0]; exact hu1c)
  have ua' := isUnit_of_isUnit_quotPowReduction X om j rb0 (by rw [hrb0']; exact isUnit_one)
  have ud' := isUnit_of_isUnit_quotPowReduction X om j rb1 (by rw [hrb1']; exact h.cu)
  have hB'0 : (B.reindex (Equiv.swap 0 1)) 0 = B 1 := by simp
  have hB'1 : (B.reindex (Equiv.swap 0 1)) 1 = B 0 := by simp
  have hg0' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] ((B.reindex (Equiv.swap 0 1)) 0) = ((ug.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • (B.reindex (Equiv.swap 0 1)) 0 := by
    rw [IsUnit.unit_spec ug, hB'0]; exact hrg
  have hg1' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] ((B.reindex (Equiv.swap 0 1)) 1) =
      B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] (B 0)) 1 • (B.reindex (Equiv.swap 0 1)) 0 + ((ug0.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • (B.reindex (Equiv.swap 0 1)) 1 := by
    rw [IsUnit.unit_spec ug0, hB'0, hB'1]; exact hγ1.trans (add_comm _ _)
  have hb0' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] ((B.reindex (Equiv.swap 0 1)) 0) = ((ud'.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • (B.reindex (Equiv.swap 0 1)) 0 := by
    rw [IsUnit.unit_spec ud', hB'0]; exact hrb1
  have hb1' : WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3] ((B.reindex (Equiv.swap 0 1)) 1) = (0 : BaseWittLevelRing X om (j + 1)) • (B.reindex (Equiv.swap 0 1)) 0 + ((ua'.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) • (B.reindex (Equiv.swap 0 1)) 1 := by
    rw [IsUnit.unit_spec ua', zero_smul, zero_add, hB'1]; exact hrb0
  have hρ := closure_unit_mul_inv_eq_top_of_sub_one X hX om j rg _ ug ug0 hrg' hy0
  have hnum := isUnit_quotPowReduction_mul_sub_mul X hX om j _ rb0 rb1 hy1 hrb0' hrb1'
  have ht := isUnit_commutator_corner X om j rg _ rb1 rb0 _ ug ug0 ud' ua' hnum
  intro b
  rw [← toLin_reindex_swap_upper_eq_lower]
  exact upper_unipotent_mem_of_isUnit_commutator (B.reindex (Equiv.swap 0 1)) (GapWordCompressions X om hA j (List.replicate N (LetterBeta X h3)) hE (replicate_beta_mem_gapLetters X h3 N)) (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3]) (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterBeta X h3])
    ⟨[LetterGamma X h3], by simpa using letterGamma_mem X h3, rfl⟩ ⟨[LetterBeta X h3], by simpa using letterBeta_mem X h3, rfl⟩
    ug.unit ug0.unit ud'.unit ua'.unit
    (B.repr (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) [LetterGamma X h3] (B 0)) 1) 0 hg0' hg1' hb0' hb1' hρ ht b

end Hzk
end G
end PadicSections
