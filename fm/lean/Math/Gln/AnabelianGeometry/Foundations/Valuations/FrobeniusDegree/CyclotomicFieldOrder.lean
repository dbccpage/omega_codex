import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.FieldSizeExponents
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.RootCardinality
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.MultiplicativeOrderUnbounded

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicLevelOrder

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem root_frob {F : Type} [Field F] (hp : p.Prime) (b : ℕ) {x : F} (hx : x ^ (l ^ b) = 1) :
    x ^ (p ^ orderOf (p : ZMod (l ^ b))) = x := by
  obtain ⟨k, hk⟩ := OrderModPrimePower.dvd_pow_ord p l b hp
  have hle : 1 ≤ p ^ orderOf (p : ZMod (l ^ b)) := Nat.one_le_pow _ _ hp.pos
  have : p ^ orderOf (p : ZMod (l ^ b)) = l ^ b * k + 1 := by omega
  rw [this, pow_succ, pow_mul, hx, one_pow, one_mul]

theorem Qb_eq_pow_orderOf (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (hO : OmAx l D)
    (b : ℕ) : Qb l D b = p ^ orderOf (p : ZMod (l ^ b)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha, hQ⟩ := ConstantFieldTowerCard.exists_Qb_eq_prime_pow (D := D) hp hl hpl b
  have hdv := ConstantFieldTowerCard.pow_dvd_Qb_sub_one (D := D) hp hl hpl hO b
  rw [hQ] at hdv
  have hopos := OrderModPrimePower.ord_pos p l b hp hl hpl
  have hoa : orderOf (p : ZMod (l ^ b)) ∣ a := by
    apply orderOf_dvd_of_pow_eq_one
    have hle : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
    have h1 : p ^ a ≡ 1 [MOD l ^ b] := ((Nat.modEq_iff_dvd' hle).2 hdv).symm
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hsub : (rootsField D.Om l b : Set D.Om) ⊆
      ((FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ D.Om p (orderOf (p : ZMod (l ^ b))) : Finset D.Om) : Set D.Om) := by
    have hcl : rootsField D.Om l b ≤
        RingHom.eqLocusField (iterateFrobenius D.Om p (orderOf (p : ZMod (l ^ b)))) (RingHom.id D.Om) := by
      unfold rootsField
      rw [Subfield.closure_le]
      intro x hx
      show iterateFrobenius D.Om p _ x = x
      rw [iterateFrobenius_def]
      exact root_frob hp b hx
    intro x hx
    have hx' := hcl hx
    rw [Finset.mem_coe, FrobeniusFixedRootsCard.mem_frobeniusPowFixedRoots_iff hp hopos]
    have : iterateFrobenius D.Om p (orderOf (p : ZMod (l ^ b))) x = x := hx'
    rwa [iterateFrobenius_def] at this
  have hcard : Qb l D b ≤ p ^ orderOf (p : ZMod (l ^ b)) := by
    have h1 := Nat.card_mono (Finset.finite_toSet _) hsub
    have h2 : Nat.card (((FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ D.Om p (orderOf (p : ZMod (l ^ b))) : Finset D.Om) : Set D.Om)) =
        (FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ D.Om p (orderOf (p : ZMod (l ^ b)))).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have h3 : Qb l D b = Nat.card ((rootsField D.Om l b : Set D.Om)) := rfl
    rw [h3]
    exact le_trans (h2 ▸ h1) (FrobeniusFixedRootsCard.card_le hp hopos)
  rw [hQ] at hcard ⊢
  have hle : a ≤ orderOf (p : ZMod (l ^ b)) := (Nat.pow_le_pow_iff_right hp.one_lt).1 hcard
  have hge := Nat.le_of_dvd ha hoa
  rw [le_antisymm hle hge]

end CyclotomicLevelOrder
end G
end PadicSections

end
