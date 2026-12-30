import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.DiscretePlaces
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

namespace PadicSections
namespace H

open PadicSections.B

variable {K F' : Type} [Field K] [Field F'] [Algebra K F']

theorem LNormB_mem (P : HPlace K F') {t : F'} (ht : IsUnif P t) : t ∈ P.1 :=
  (P.1.valuation_le_one_iff t).1 ht.1.le

theorem LNormB_irr (P : HPlace K F') {t : F'} (ht : IsUnif P t) :
    Irreducible (⟨t, LNormB_mem P ht⟩ : P.1) := by
  have hv0 := Voc_unif_ne_zero P ht
  refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
  · exact (ne_of_lt ht.1) ((P.1.valuation_eq_one_iff _).1 hu)
  · by_contra hne
    push Not at hne
    have ha : P.1.valuation a < 1 :=
      (P.1.valuation_lt_one_or_eq_one a).resolve_right fun h => hne.1 ((P.1.valuation_eq_one_iff a).2 h)
    have hb : P.1.valuation b < 1 :=
      (P.1.valuation_lt_one_or_eq_one b).resolve_right fun h => hne.2 ((P.1.valuation_eq_one_iff b).2 h)
    have hab' : t = (a : F') * b := congrArg Subtype.val hab
    have h1 := ht.2 _ ha
    have h2 := ht.2 _ hb
    have h3 : P.1.valuation t ≤ P.1.valuation t * P.1.valuation t := by
      conv_lhs => rw [hab', map_mul]
      exact mul_le_mul' h1 h2
    have h4 : P.1.valuation t * P.1.valuation t < P.1.valuation t := by
      calc P.1.valuation t * P.1.valuation t < 1 * P.1.valuation t :=
            mul_lt_mul_of_pos_right ht.1 (zero_lt_iff.2 hv0)
        _ = P.1.valuation t := one_mul _
    exact absurd (h3.trans_lt h4) (lt_irrefl _)

theorem place_isDiscreteValuationRing₂ (hF : IsFunField K F') (P : HPlace K F') : IsDiscreteValuationRing P.1 := by
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF P
  have hv0 := Voc_unif_ne_zero P ht
  have ht0 : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨t, LNormB_mem P ht⟩, LNormB_irr P ht, fun {x} hx => ?_⟩
  have hx0 : (x : F') ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, hn⟩ := PadicSections.Y.B_disc hF P ht hx0
  have hx1 : P.1.valuation x ≤ 1 := P.1.valuation_le_one x
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := by
    rcases n with k | k
    · exact ⟨k, rfl⟩
    · exfalso
      rw [hn, zpow_negSucc] at hx1
      have : P.1.valuation t ^ (k + 1) < 1 := pow_lt_one₀ zero_le ht.1 (Nat.succ_ne_zero k)
      have h5 : 1 < (P.1.valuation t ^ (k + 1))⁻¹ := one_lt_inv_iff₀.2 ⟨pow_pos (zero_lt_iff.2 hv0) _, this⟩
      exact absurd (h5.trans_le hx1) (lt_irrefl _)
  rw [zpow_natCast] at hn
  have e : P.1.valuation (x : F') = P.1.valuation (((⟨t, LNormB_mem P ht⟩ : P.1) ^ k : P.1) : F') := by
    rw [hn]; simp
  obtain ⟨u, hu⟩ := (P.1.valuation_eq_iff _ _).1 e
  refine ⟨k, u, Subtype.ext ?_⟩
  rw [← hu]; push_cast; ring

end H
end PadicSections
