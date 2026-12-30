import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.LinearForms
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.DigitWordNondivisibility
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.WordCharacterInvariance

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel B

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k)
  (ht : Idx X.J X.t → Kt)

theorem exists_infix_good_of_character_eq_one (hL : IsFunField X.k Kt) (hnz : ∀ i, ht i ≠ 0) (hEy : LinearFactorProduct₃ yt Fs ≠ 0)
    (hFin : FiniteZerosAndPoles) (hq3 : 3 ≤ qq X) (ist : Idx X.J X.t) (b : ℕ) (j : Fin X.J)
    (f : ℕ) (hf : qq X = p ^ f) (hf1 : 1 ≤ f)
    [Finite (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt)] :
    ∃ w1 : List (LetterTuple X), (∀ d ∈ w1, d ∈ Slj X j) ∧ ∀ w : List (LetterTuple X), (∀ d ∈ w, d ∈ Slj X j) →
      w1.IsInfix w → (∀ g, wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g w = 1) → ∀ κ', b + κ' + 1 ≤ w.length →
      IsGoodExponent (p := p) X Kt yt Fs ht ist b κ' w.length (DigitWordValue (qq X) (w.map (LetterToNat X))) := by
  obtain ⟨ι, _, l, hl, hP⟩ := exists_linear_forms_cusp_valuation_ne_one X Kt yt Fs ht hL hnz hEy hFin hq3 ist
  obtain ⟨w1, hw1, hw⟩ := exists_infix_not_dvd_linearForm X hq3 j ι l hl
  refine ⟨w1, hw1, ?_⟩
  intro w hwS hinf hch κ' hlen
  set x0 := DigitWordValue (qq X) (w.map (LetterToNat X)) with hx0
  set N := qq X ^ w.length - 1 with hN
  obtain ⟨h1, h2, h3⟩ := hP x0 N (hw w hwS hinf)
  have hbnd := digitWordValue_lt_pow_length X w
  have hNle : x0 ist ≤ N := Nat.le_sub_one_of_lt (hbnd ist)
  have hlt : x0 ist < N := by
    rcases Nat.lt_or_eq_of_le hNle with h | h
    · exact h
    · exact absurd (by rw [h]) h1
  have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) hlt
  refine ⟨hbnd, ?_, ?_, h2 hN1, h3 hN1, hlt⟩
  · have e1 : p ^ b ∣ qq X ^ b := by
      rw [hf, ← pow_mul]; exact pow_dvd_pow p (by nlinarith)
    have e2 : qq X ^ b * qq X ^ (κ' + 1) ∣ qq X ^ w.length := by
      rw [← pow_add]; exact pow_dvd_pow _ (by omega)
    exact (mul_dvd_mul_right e1 _).trans e2
  · intro de hde
    exact apply_monomial_digitWordValue_of_character_eq_one X om Kt yt ht hnz ⟨de, hde⟩ w (hch _)

end

end Hzk
end G
end PadicSections
