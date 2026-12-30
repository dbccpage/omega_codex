import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem pow_eq_pow_mod_of_pow_eq_one₁₀ {G : Type} [Monoid G] (x : G) (m a : ℕ) (h : x ^ m = 1) :
    x ^ a = x ^ (a % m) := by
  conv_lhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, h, one_pow, one_mul]

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isHecke_powMonoidHom_comp {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (h : IsHecke M ch) (e : ℕ) :
    IsHecke M ((powMonoidHom e).comp ch) := by
  obtain ⟨⟨n, hn, h1⟩, h2, h3⟩ := h
  refine ⟨⟨n, hn, fun x => ?_⟩, fun x hx => ?_, fun x hx hM => ?_⟩
  · simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    rw [← pow_mul, mul_comm, pow_mul, h1 x, one_pow]
  · simp [h2 x hx]
  · simp [h3 x hx hM]

theorem trivAt_powMonoidHom_comp {R : Type} [CommMonoid R] {x0 : B.HPlace ka K}
    {ch : Ide ka K →* Rˣ} (h : TrivAt x0 ch) (e : ℕ) :
    TrivAt x0 ((powMonoidHom e).comp ch) := by
  intro x hx
  simp [h x hx]

theorem valuation_pow_sub_one_lt_one₆ (V : B.HPlace ka K) (x : K) (hx : V.1.valuation x = 1)
    (h1 : V.1.valuation (x - 1) < 1) (m : ℕ) : V.1.valuation (x ^ m - 1) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : x ^ (m + 1) - 1 = x ^ m * (x - 1) + (x ^ m - 1) := by ring
    rw [this]
    refine V.1.valuation.map_add_lt ?_ ih
    rw [map_mul, map_pow, hx, one_pow, one_mul]
    exact h1

theorem exists_not_dvd_valuation_pow_sub_one_lt_one (p : ℕ) (hp : p.Prime) [Finite ka] [CharP ka p]
    (hK : B.IsFunField ka K) (V : B.HPlace ka K) :
    ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ ∀ a : K, V.1.valuation a = 1 → ∀ m : ℕ,
      V.1.valuation (a ^ (N * m) - 1) < 1 := by
  obtain ⟨D, hD, h⟩ := exists_valuation_frobenius_sub_lt_one₂ ka K hK V
  letI := Fintype.ofFinite ka
  have hq : p ∣ Nat.card ka := by
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff ka p _).1 (FiniteField.cast_card_eq_zero ka)
  have hq1 : 1 < Nat.card ka := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hqD : p ∣ Nat.card ka ^ D := dvd_pow hq (by omega)
  have hpos : 1 < Nat.card ka ^ D := Nat.one_lt_pow (by omega) hq1
  refine ⟨Nat.card ka ^ D - 1, by omega, fun hd => ?_, fun a ha m => ?_⟩
  · have h1 : p ∣ Nat.card ka ^ D - (Nat.card ka ^ D - 1) := Nat.dvd_sub hqD hd
    rw [show Nat.card ka ^ D - (Nat.card ka ^ D - 1) = 1 by omega] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  · have haV : a ∈ V.1 := (V.1.valuation_le_one_iff a).1 (le_of_eq ha)
    have h0 := h a haV
    have e : a ^ Nat.card ka ^ D - a = a * (a ^ (Nat.card ka ^ D - 1) - 1) := by
      conv_lhs => rw [show Nat.card ka ^ D = (Nat.card ka ^ D - 1) + 1 by omega]
      ring
    rw [e, map_mul, ha, one_mul] at h0
    rw [pow_mul]
    refine valuation_pow_sub_one_lt_one₆ V _ ?_ h0 m
    rw [map_pow, ha, one_pow]

end FunctionFieldLFunctionRoots
end G
end PadicSections
