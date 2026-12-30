import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.Logarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Words.ExtensionByZero
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.TruncatedMagnusSeries.Top AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem truncatedOperator_eq_infiniteMatrixMulVec {R : ℕ} (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (y : W0 R 4 → ℂ_[p]) :
    tt p Θ y = infiniteMatrixMulVec p Θ y := by
  funext i
  simp [tt, app_eq, Matrix.mulVec, dotProduct]

theorem eq_nil_of_word_length_lt_one {R : ℕ} (w : W0 R 4) (hw : w.1.length < 1) : w = emptyWord :=
  Subtype.ext (List.length_eq_zero_iff.1 (by omega))

theorem cuspLogarithm_holds₃ : CuspProperty p := by
  intro H0 F _ _ _ _ _ _ ρ R b μ hB hμ Θ hΘ f z hf hz htr
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨D, hD⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H0 F ρ R b μ hB hμ 4 _ _ hf h1
  obtain ⟨Df, hDf⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H0 F ρ R b μ hB hμ 4 _ _ hf hf
  obtain ⟨D2, hD2⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H0 F ρ R b μ hB hμ 2 _ _ hf h1
  obtain ⟨u2, hu20, hu2, -⟩ := htr D2 hD2
  set u : W0 R 4 → ℂ_[p] := wordExtendByZero p 4 u2 with hu
  have hu0 : u emptyWord = 1 := by rw [hu, wordExtendByZero_of p u2 emptyWord (by simp)]; exact hu20
  have hDu : ∀ w : W0 R 4, w.1.length < 3 → infiniteMatrixMulVec p D u w = 0 := by
    intro w hw
    have htr2 := AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_trunc p (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p) ρ b μ hμ (by norm_num : 2 ≤ 4) f
      (fun _ => 1) D2 D hD2 hD u
    rw [hu, wordExtendByZero_tr p (by norm_num : 2 ≤ 4), hu2] at htr2
    have h3 := congrFun htr2 ⟨w.1, by omega⟩
    exact h3.symm
  obtain ⟨ui, hui0, hm, hm'⟩ := exists_truncMul_inverse u hu0
  set L := lg p (mu0 p μ 4 z - truncOne) with hLdef
  have hLf : infiniteMatrixMulVec p Df L = L := infiniteMatrixMulVec_log_eq_self p ρ hμ f z hz Df hDf
  have hx0 : (mu0 p μ 4 z - truncOne : W0 R 4 → ℂ_[p]) emptyWord = 0 := by simp [magnusTruncation_emptyWord p hμ, truncOne]
  have hL0 : L emptyWord = 0 := by simp [hLdef, lg, truncMul_emptyWord, hx0]
  have hL1 := AbsoluteGrothendieck.TruncatedMagnusSeries.Top.derivativeLeibnizRule_holds p H0 F ρ R b μ hμ 4 f (fun _ => 1) (fun _ => 1) D Θ D hD hΘ hD
  have hL2 := AbsoluteGrothendieck.TruncatedMagnusSeries.Top.derivativeLeibnizRule_holds p H0 F ρ R b μ hμ 4 f f (fun _ => 1) Df D D hDf hD hD
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = truncMul ui (truncMul L u) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = truncMul ui (infiniteMatrixMulVec p D u) := ⟨_, rfl⟩
  have huξ : truncMul u ξ = truncMul L u := by rw [hξ, ← truncMul_assoc, hm, truncOne_truncMul]
  have huβ : truncMul u β = infiniteMatrixMulVec p D u := by rw [hβ, ← truncMul_assoc, hm, truncOne_truncMul]
  have key : truncMul u (ξ + truncMul ξ β) = truncMul u (truncMul β ξ + infiniteMatrixMulVec p Θ ξ) := by
    have e1 := hL2 L u
    rw [hLf] at e1
    have e2 := hL1 u ξ
    rw [huξ] at e2
    calc truncMul u (ξ + truncMul ξ β) = truncMul L u + truncMul L (infiniteMatrixMulVec p D u) := by
          rw [truncMul_add, ← truncMul_assoc, huξ, truncMul_assoc, huβ]
      _ = truncMul (infiniteMatrixMulVec p D u) ξ + truncMul u (infiniteMatrixMulVec p Θ ξ) := by rw [← e1, e2]
      _ = _ := by rw [← huβ, truncMul_assoc, ← truncMul_add]
  have key2 : ξ + truncMul ξ β = truncMul β ξ + infiniteMatrixMulVec p Θ ξ := by
    have := congrArg (truncMul ui) key
    rwa [← truncMul_assoc, ← truncMul_assoc, hm', truncOne_truncMul, truncOne_truncMul] at this
  have hinv : ∀ i, ui (s1 i) = -u (s1 i) := by
    intro i
    have := congrFun hm' (s1 i)
    rw [truncMul_apply_one_letter] at this
    simp only [truncOne, hu0, hui0] at this
    simp at this
    linear_combination this
  have hξ1 : ∀ i, ξ (s1 i) = L (s1 i) := by
    intro i
    rw [hξ, truncMul_apply_one_letter, truncMul_apply_one_letter, truncMul_emptyWord, hL0, hui0, hu0]
    ring
  refine ⟨ξ, β, fun i => u (s1 i), ?_, ?_, ?_, hξ1, ?_⟩
  · intro w hw
    rw [eq_nil_of_word_length_lt_one w hw, hξ, truncMul_emptyWord, truncMul_emptyWord, hL0]
    ring
  · intro w hw
    rw [hβ, truncMul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hDu _ (by simp; omega), mul_zero]
  · rw [truncatedOperator_eq_infiniteMatrixMulVec]
    linear_combination (-1 : W0 R 4 → ℂ_[p]) * key2
  · intro i j
    rw [hξ1 i, hξ1 j, hξ, truncMul_apply_two_letters, truncMul_apply_two_letters, truncMul_apply_one_letter, truncMul_emptyWord, hL0, hui0, hu0]
    have hi := hinv i
    simp only [s1] at hi
    rw [hi]
    ring
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
