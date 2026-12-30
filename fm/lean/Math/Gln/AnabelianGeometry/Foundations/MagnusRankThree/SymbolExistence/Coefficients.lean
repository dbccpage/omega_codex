import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.Statements
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.CommutativeCharacter
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.LetterImages
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.ProductOfPowers

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration MvPolynomial

theorem stepSymbolCoeff_holds : StepSymbolCoeff := by
  intro p _ hp5 g F _ _ x hF ab hab hadd hx κ w r m hrw hwm φ hφ f hf s hs μ hμ
  have hnR : (p : ZMod (p ^ (m + r))) ^ (m + r) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hn : (p : MvPolynomial (SL g) (ZMod (p ^ (m + r)))) ^ (m + r) = 0 := by
    rw [← map_natCast (C : ZMod (p ^ (m + r)) →+* MvPolynomial (SL g) (ZMod (p ^ (m + r)))) p,
      ← map_pow, hnR, map_zero]
  have hw : 1 ≤ w := by omega
  have hp3 : 3 ≤ p := by omega
  have h1 := WordRingCharacter.chi_phi hp3 hn (by omega) hw (AdaptedLetterInverse.standardLetterImage (m + r) g κ) x hF ab hab hadd hx
    φ hφ f
  obtain ⟨q, hq⟩ := PowerProductValues.prod_val hp3 hw hwm hn (by omega) (by omega)
    (AdaptedLetterInverse.standardLetterImage (m + r) g κ) (ab f) hf
  have h2 := congrArg (WordRingCharacter.chi g w (m + r) hn hw (AdaptedLetterInverse.standardLetterImage (m + r) g κ)) hs
  rw [WordRingCharacter.chi_mk, map_sub, map_one, h1, hq, add_sub_cancel_left] at h2
  replace h2 := (AdaptedLetterInverse.back_eq (p := p) (m + r) g w κ (wordCombToFreeAlgebra s)).symm.trans h2
  have h3 := congrArg (coeff (Multiset.toFinsupp μ)) h2
  rw [WordLiftLinearPart.coeff_lift] at h3
  have hlin : WordLiftLinearPart.Lin ((p : MvPolynomial (SL g) (ZMod (p ^ (m + r)))) ^ m *
      ∑ i, ((q i : ℕ) : MvPolynomial (SL g) (ZMod (p ^ (m + r)))) * AdaptedLetterInverse.standardLetterImage (m + r) g κ i) := by
    rw [← map_natCast (C : ZMod (p ^ (m + r)) →+* MvPolynomial (SL g) (ZMod (p ^ (m + r)))) p,
      ← map_pow]
    apply WordLiftLinearPart.lin_C_mul
    apply WordLiftLinearPart.lin_sum
    intro i _
    rw [← map_natCast (C : ZMod (p ^ (m + r)) →+* MvPolynomial (SL g) (ZMod (p ^ (m + r)))) (q i)]
    apply WordLiftLinearPart.lin_C_mul
    apply WordLiftLinearPart.lin_sum
    intro b _
    exact WordLiftLinearPart.lin_C_mul _ (WordLiftLinearPart.lin_X b)
  rw [hlin μ hμ, ← pow_mul] at h3
  exact WordLiftLinearPart.dvd_of_zmod Fact.out _ h3

end MagnusRankThree
end PadicSections
