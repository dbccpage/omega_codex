import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.Homomorphism

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K]

theorem valuation_eq_one_of_mem_of_inv_mem₃ {E : Type} [Field E] (w : ValuationSubring E) (u : E) (h0 : u ≠ 0)
    (hu : u ∈ w) (hu' : u⁻¹ ∈ w) : w.valuation u = 1 := by
  have h1 := (w.valuation_le_one_iff u).2 hu
  have h2 := (w.valuation_le_one_iff u⁻¹).2 hu'
  rw [map_inv₀] at h2
  have hv0 : w.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hv0)).1 h2)

theorem valuation_constant_eq_one {ka : Type} [Field ka] [Finite ka] [Algebra ka K]
    (w : ValuationSubring (HE.Cl K)) (c : ka) (hc : c ≠ 0) :
    w.valuation (algebraMap K (HE.Cl K) (algebraMap ka K c)) = 1 := by
  haveI := Fintype.ofFinite ka
  have hq : c ^ (Fintype.card ka - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
  have h2 : 1 < Fintype.card ka := Fintype.one_lt_card
  have hne : Fintype.card ka - 1 ≠ 0 := by omega
  have e : (w.valuation (algebraMap K (HE.Cl K) (algebraMap ka K c))) ^ (Fintype.card ka - 1) =
      1 ^ (Fintype.card ka - 1) := by
    rw [← map_pow, ← map_pow, ← map_pow, hq, map_one, map_one, map_one, one_pow]
  exact pow_left_injective hne e

theorem kummerRatio_eq_one_of_inertAt {ka : Type} [Field ka] [Finite ka] [Algebra ka K] {n : ℕ} [NeZero n]
    {ζ0 : ka} (hζ0 : IsPrimitiveRoot ζ0 n) (h : Kˣ) (w : ValuationSubring (HE.Cl K)) (b : K)
    (hb : b ≠ 0) (hu : algebraMap K (HE.Cl K) ((h : K) / b ^ n) ∈ w)
    (hu' : algebraMap K (HE.Cl K) (b ^ n / (h : K)) ∈ w) (i : HE.GK K) (hi : HE.InertAt i w) :
    kummerRatio n h i = 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hy := chosenNthRoot_ne hn (h : K) h.ne_zero
  have hpow := chosenNthRoot_pow hn (algebraMap K (HE.Cl K) (h : K))
  have hkp := kummerRatio_pow hn h i
  unfold kummerRatio at hkp ⊢
  generalize chosenNthRoot n (algebraMap K (HE.Cl K) (h : K)) = y at *
  set b' := algebraMap K (HE.Cl K) b
  have hb' : b' ≠ 0 := by simpa [b'] using hb
  set U := algebraMap K (HE.Cl K) ((h : K) / b ^ n)
  have hU0 : U ≠ 0 := by simpa [U] using div_ne_zero h.ne_zero (pow_ne_zero n hb)
  have hUinv : U⁻¹ ∈ w := by
    have : U⁻¹ = algebraMap K (HE.Cl K) (b ^ n / (h : K)) := by
      simp only [U, ← map_inv₀, inv_div]
    rw [this]; exact hu'
  have hvU := valuation_eq_one_of_mem_of_inv_mem₃ w U hU0 hu hUinv
  set z := y / b'
  have hz : z ^ n = U := by
    simp only [z, U, div_pow, hpow, map_div₀, map_pow, b']
  have hvz : w.valuation z = 1 := by
    have e : (w.valuation z) ^ n = 1 ^ n := by rw [← map_pow, hz, hvU, one_pow]
    exact pow_left_injective (NeZero.ne n) e
  have hzw : z ∈ w := (w.valuation_le_one_iff z).1 (le_of_eq hvz)
  set r := i y / y
  have hiz : i z - z = z * (r - 1) := by
    simp only [z, r, map_div₀, AlgEquiv.commutes, b']
    field_simp
  have hζ' := (hζ0.map_of_injective (algebraMap ka K).injective).map_of_injective
    (algebraMap K (HE.Cl K)).injective
  obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one hkp
  by_contra hr1
  have hc : ζ0 ^ j - 1 ≠ 0 := by
    intro h0
    apply hr1
    change r = 1
    rw [← hj, ← map_pow, ← map_pow, sub_eq_zero.1 h0, map_one, map_one]
  have hvc := valuation_constant_eq_one (K := K) w _ hc
  have hrc : r - 1 = algebraMap K (HE.Cl K) (algebraMap ka K (ζ0 ^ j - 1)) := by
    rw [map_sub, map_sub, map_one, map_one, map_pow, map_pow, hj]
  have hlt := hi.2 z hzw
  rw [hiz, map_mul, hvz, hrc, hvc, one_mul] at hlt
  exact lt_irrefl _ hlt

end FunctionFieldLFunctionRoots
end G
end PadicSections
