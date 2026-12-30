import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.PowerCongruence
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.FiniteFieldCard
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.PlaceExists
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.FrobeniusDegree

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusMultipleDegreeExists

open HE

theorem cFrobDeg_holds : FrobeniusOfMultipleDegree := by
  intro p hp c hc n hn hcn
  obtain ⟨W, hW, hy0⟩ := PlaceWithGivenResidue.place_exists c hc
  have hWt : W ≠ ⊤ := by
    intro hT
    rcases (valuation_lt_one_iff_eq_zero_or_inv_not_mem₇ W (cX p - c)).mp hW with h | h
    · exact hy0 h
    · exact h (hT ▸ ValuationSubring.mem_top _)
  haveI := finite_residueField_below (ratFunc_isFunctionField p) W hWt
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField (below W)) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (below W))]
    have : ((p : ℕ) : below W) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  haveI : CharP (IsLocalRing.ResidueField (below W)) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
  have hall : ∀ z : IsLocalRing.ResidueField (below W), z ^ (p ^ n) = z := by
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    push_cast
    show (W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))).valuation _ < 1
    rw [comap_valuation_lt_one_iff_map, map_sub, map_pow]
    exact FrobeniusCongruenceAtPlace.pow_close W hc hcn hW a a.2
  obtain ⟨k, hk⟩ := FiniteFieldCardPower.card_pow_eq hall
  obtain ⟨g, hst, hcg⟩ := exists_frobenius_algClosure_pow_card W k
  refine ⟨W, hW, g, hn, hst, fun a ha => ?_⟩
  have := hcg a ha
  rwa [hk] at this

end FrobeniusMultipleDegreeExists
end G
end PadicSections

end
