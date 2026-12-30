import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace Nf0DfC

theorem valuation_comap_lt_one_iff₁₃ {F C : Type} [Field F] [Field C] (f : F →+* C) (u : ValuationSubring C) (x : F) :
    (u.comap f).valuation x < 1 ↔ u.valuation (f x) < 1 := by
  rw [FrobeniusConjugation₂.lt1, FrobeniusConjugation₂.lt1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero_iff f f.injective]

theorem res_int (k : Type) [Field k] (r : ℕ) (hr : r.Prime) (hc : Nat.card k = r) (h0 : (r : k) = 0) :
    ∀ z : k, ∃ n : ℤ, (n : k) = z := by
  have := Fact.mk hr
  have : CharP k r := (CharP.charP_iff_prime_eq_zero hr).2 h0
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [hc]; exact hr.ne_zero)
  let φ : ZMod r →+* k := ZMod.castHom (dvd_refl r) k
  have hb : Function.Bijective φ :=
    φ.injective.bijective_of_nat_card_le (by rw [hc, Nat.card_zmod])
  intro z
  obtain ⟨a, rfl⟩ := hb.2 z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  exact ⟨n, by simp [φ]⟩

theorem res_eq_iff {F : Type} [Field F] (V : ValuationSubring F) (a b : V) :
    IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : F) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

end Nf0DfC
end G
end PadicSections
