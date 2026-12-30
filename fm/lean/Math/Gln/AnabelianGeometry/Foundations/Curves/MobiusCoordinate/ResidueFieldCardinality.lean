import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.FrobeniusExistenceStatement

noncomputable section

namespace PadicSections
namespace G

theorem card_residueField_below_eq_prime_pow {C : Type} [Field C] (p : ℕ) [hp : Fact p.Prime] [CharP C p]
    (Fr : HE.GK C) (u : ValuationSubring (HE.Cl C)) (hFr : HE.FrobAt Fr u) :
    ∃ f : ℕ, 1 ≤ f ∧ Nat.card (IsLocalRing.ResidueField (HE.below u)) = p ^ f := by
  set R := IsLocalRing.ResidueField (HE.below u)
  have hq0 : Nat.card R ≠ 0 := by
    intro h0
    have h := hFr.2 0 u.zero_mem
    rw [h0, map_zero, pow_zero, zero_sub, Valuation.map_neg, map_one] at h
    exact lt_irrefl _ h
  have : Finite R := Nat.finite_of_card_ne_zero hq0
  have : Fintype R := Fintype.ofFinite R
  have hb : ((p : ℕ) : HE.below u) = 0 := by
    apply Subtype.ext
    simp
  have hR : ((p : ℕ) : R) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (HE.below u)) p, hb, map_zero]
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 hR
  obtain ⟨n, -, hn⟩ := FiniteField.card R p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

end G
end PadicSections

end
