import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.MatrixEntries

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem exists_inv_mem_submonoid_of_finite {M : Type} [Monoid M] [Finite M] (S : Submonoid M) (g : M) (hg : g ∈ S) (hu : IsUnit g) :
    ∃ h ∈ S, h * g = 1 ∧ g * h = 1 := by
  obtain ⟨n, hn, hid⟩ := exists_pow_mul_pow_eq_self_of_finite g
  have hun : IsUnit (g ^ n) := hu.pow n
  have h1 : g ^ n = 1 := hun.mul_left_cancel (by rw [mul_one]; exact hid)
  refine ⟨g ^ (n - 1), S.pow_mem hg _, ?_, ?_⟩
  · rw [← pow_succ, Nat.sub_add_cancel hn, h1]
  · rw [← pow_succ', Nat.sub_add_cancel hn, h1]

variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) =
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)

include hX hA hN1 hN hE in
theorem isUnit_det_wordCompression (B : Module.Basis (Fin 2) (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j (List.replicate N (LetterBeta X h3))))
    (hB0 : PsiIterate X om j (B 0) = Polynomial.X * (Polynomial.X - C (cK X om 1)))
    (hB1 : PsiIterate X om j (B 1) = Polynomial.X * (Polynomial.X - C 1))
    (w : List (SiV X)) (hw : ∀ z ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 w z = z) :
    IsUnit (LinearMap.det (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) w)) := by
  have hu : List.replicate N (LetterBeta X h3) ≠ [] := by simp; omega
  have hS1 := map_replicate_letterBeta_level_one_eq_spanXXSq X hX om h3 N hN1 hN
  have hid1 : ∀ z ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 (List.replicate N (LetterBeta X h3)) z = z :=
    fun z hz => by rw [polyWordOperator_rep]; exact betaLetter_pow_fixes_span_X_X_sq X hX om h3 N hN z hz
  have hdn : ∀ y, PsiIterate X om j (WordCompression X om hA j (List.replicate N (LetterBeta X h3)) w y) =
      PsiIterate X om j y := by
    intro y
    rw [psiIterate_wordCompression X om hA j _ hX hu hE hS1 hid1 w y]
    exact hw _ (psiIterate_mem_spanXXSq X om hA j _ hu hE hS1 _ y.2)
  have coord := quotPowReduction_repr_eq X hX om hA j _ B hB0 hB1
  obtain ⟨e00, e10⟩ := coord (WordCompression X om hA j _ w (B 0)) 1 0 (by rw [hdn, hB0, one_smul, zero_smul, add_zero])
  obtain ⟨e01, e11⟩ := coord (WordCompression X om hA j _ w (B 1)) 0 1 (by rw [hdn, hB1, one_smul, zero_smul, zero_add])
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  apply isUnit_of_isUnit_quotPowReduction X om j
  simp only [LinearMap.toMatrix_apply, map_sub, map_mul]
  rw [e00, e10, e01, e11]
  simp

end Hzk
end G
end PadicSections
