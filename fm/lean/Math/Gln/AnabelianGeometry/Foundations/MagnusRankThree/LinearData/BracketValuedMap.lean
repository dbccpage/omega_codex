import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.BracketAdditivity
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeNormalFormStatements

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem bracketValuedMap_eq_smul_or_eq_zero (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g) :
    (∀ d, 2 ≤ d → ∀ θ : (Fin 3 → ZMod p) →ₗ[ZMod p] ModPWordComb p (SL g),
      (∀ u, ∃ f ∈ rankThreeSymbolSubgroup g (by omega), M3Homog (d - 1) f ∧ θ u = wordBracket (rankThreeLetter g hg) u (wordCombModP p f)) →
      θ (Pi.single 0 1) = 0 →
      (d = 2 → ∃ c : ZMod p, ∀ u, θ u = c • wordBracket (rankThreeLetter g hg) u
        (letterSpanElement (rankThreeLetter g hg) (Pi.single 0 (1 : ZMod p)))) ∧
      (3 ≤ d → θ = 0)) := by
  intro d hd θ hθ h0
  have n01 : rankThreeLetter g hg 0 ≠ rankThreeLetter g hg 1 := by simp [rankThreeLetter]
  have n02 : rankThreeLetter g hg 0 ≠ rankThreeLetter g hg 2 := by simp [rankThreeLetter]
  have n12 : rankThreeLetter g hg 1 ≠ rankThreeLetter g hg 2 := by simp [rankThreeLetter]
  obtain ⟨f1, hf1, hh1, e1⟩ := hθ (Pi.single 1 1)
  obtain ⟨f2, hf2, hh2, e2⟩ := hθ (Pi.single 2 1)
  obtain ⟨f01, -, -, e01⟩ := hθ (Pi.single 0 1 + Pi.single 1 1)
  obtain ⟨f02, -, -, e02⟩ := hθ (Pi.single 0 1 + Pi.single 2 1)
  obtain ⟨f12, -, -, e12⟩ := hθ (Pi.single 1 1 + Pi.single 2 1)
  obtain ⟨obj74, -, -, obj62⟩ := hθ (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1)
  simp only [wordBracket_add_left, wordBracket_single, map_add, h0, zero_add] at e1 e2 e01 e02 e12 obj62
  rw [e1] at e01 e12 obj62
  rw [e2] at e02 e12 obj62
  have hA1 := apply_eq_zero_of_bracket_eq_add_bracket _ _ n01 _ _ e01
  have hA2 := apply_eq_zero_of_bracket_eq_add_bracket _ _ n02 _ _ e02
  have h6 := e12.symm.trans obj62
  refine ⟨fun hd2 => ?_, fun hd3 => ?_⟩
  · subst hd2
    have hom1 : ∀ l : List (SL g), l.length ≠ 1 → wordCombModP p f1 l = 0 :=
      fun l hl => wordCombModP_apply_eq_zero_of_length_ne p f1 _ hh1 l hl
    have hom2 : ∀ l : List (SL g), l.length ≠ 1 → wordCombModP p f2 l = 0 :=
      fun l hl => wordCombModP_apply_eq_zero_of_length_ne p f2 _ hh2 l hl
    have hc1 := eq_single_add_single_of_length_one _ _ n01 _ hom1 hA1
    have hc2 := eq_single_add_single_of_length_one _ _ n02 _ hom2 hA2
    have a1 := letter_commutator_of_length_one (rankThreeLetter g hg 0) (rankThreeLetter g hg 1) (wordCombModP p f1 [rankThreeLetter g hg 0])
      (wordCombModP p f1 [rankThreeLetter g hg 1])
    rw [← hc1] at a1
    have a2 := letter_commutator_of_length_one (rankThreeLetter g hg 0) (rankThreeLetter g hg 2) (wordCombModP p f2 [rankThreeLetter g hg 0])
      (wordCombModP p f2 [rankThreeLetter g hg 2])
    rw [← hc2] at a2
    have q1 := congrArg (fun F : ModPWordComb p (SL g) => F [rankThreeLetter g hg 1, rankThreeLetter g hg 0]) e12
    have q2 := congrArg (fun F : ModPWordComb p (SL g) => F [rankThreeLetter g hg 2, rankThreeLetter g hg 0]) e12
    simp only [Finsupp.add_apply, letter_commutator_apply_pair] at q1 q2
    simp [n01, n02, n12, n01.symm, n02.symm, n12.symm] at q1 q2
    have hα : wordCombModP p f2 [rankThreeLetter g hg 0] = wordCombModP p f1 [rankThreeLetter g hg 0] := q2.trans q1.symm
    refine ⟨wordCombModP p f1 [rankThreeLetter g hg 0], fun u => ?_⟩
    have hv : letterSpanElement (rankThreeLetter g hg) (Pi.single 0 (1 : ZMod p)) = Finsupp.single [rankThreeLetter g hg 0] 1 := by
      simp [letterSpanElement, Fin.sum_univ_three]
    have z0 : (Finsupp.single [rankThreeLetter g hg 0] (1 : ZMod p)).mapDomain (fun l => rankThreeLetter g hg 0 :: l) -
        (Finsupp.single [rankThreeLetter g hg 0] (1 : ZMod p)).mapDomain (fun l => l ++ [rankThreeLetter g hg 0]) = 0 := by
      simp [Finsupp.mapDomain_single]
    rw [hv]
    unfold wordBracket
    rw [Fin.sum_univ_three, z0]
    conv_lhs => rw [fin_three_eq_sum_smul_single u]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h0, e1, e2, a1, a2, hα]
    module
  · have hn : 2 ≤ d - 1 := by omega
    have hX1 := wordCombModP_apply_replicate (by omega) p f1 hf1 (d - 1) hn hh1 (rankThreeLetter g hg 0)
    have hX2 := wordCombModP_apply_replicate (by omega) p f2 hf2 (d - 1) hn hh2 (rankThreeLetter g hg 0)
    have t1 := letterBracket_three_letters_vanishing _ _ _ n01 n02 n12 _ _ _ _ hA1 hA2 hX1 e12 h6
    have t2 := letterBracket_three_letters_vanishing (rankThreeLetter g hg 0) (rankThreeLetter g hg 2) (rankThreeLetter g hg 1) n02 n01 n12.symm
      (wordCombModP p f2) (wordCombModP p f1) (wordCombModP p f12) (wordCombModP p obj74) hA2 hA1 hX2
      (by rw [← sub_eq_zero] at e12 ⊢; convert e12 using 1; abel)
      (by rw [← sub_eq_zero] at h6 ⊢; convert h6 using 1; abel)
    refine LinearMap.ext fun u => ?_
    conv_lhs => rw [fin_three_eq_sum_smul_single u]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h0, e1, e2, t1, t2]
    simp

end MagnusRankThree
end PadicSections
