import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace UnitRootPowerCongruence

open Polynomial

theorem of_lt (P : ℤ[X]) (n : ℕ) (a b : ℕ) (h : a < b)
    (he : (AdjoinRoot.root (P.map (Int.castRingHom (ZMod n)))) ^ a =
      (AdjoinRoot.root (P.map (Int.castRingHom (ZMod n)))) ^ b) :
    ∃ a d : ℕ, 1 ≤ d ∧ ∃ Q R : ℤ[X], X ^ a * (X ^ d - 1) = P * Q + C (n : ℤ) * R := by
  set f : ℤ →+* ZMod n := Int.castRingHom (ZMod n)
  refine ⟨a, b - a, by omega, ?_⟩
  have h0 : AdjoinRoot.mk (P.map f) ((X ^ a * (X ^ (b - a) - 1) : ℤ[X]).map f) = 0 := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, map_mul, map_pow, map_sub, map_one, AdjoinRoot.mk_X]
    rw [mul_sub, ← pow_add, mul_one, Nat.add_sub_cancel' h.le, ← he, sub_self]
  obtain ⟨Qb, hQb⟩ := (AdjoinRoot.mk_eq_zero).1 h0
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective f ZMod.intCast_surjective Qb
  have h1 : ((X ^ a * (X ^ (b - a) - 1) : ℤ[X]) - P * Q).map f = 0 := by
    rw [Polynomial.map_sub, hQb, Polynomial.map_mul, sub_self]
  have h2 : C (n : ℤ) ∣ (X ^ a * (X ^ (b - a) - 1) : ℤ[X]) - P * Q := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have h3 := congrArg (fun φ : (ZMod n)[X] => φ.coeff i) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h3
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h3
  obtain ⟨R, hR⟩ := h2
  exact ⟨Q, R, by rw [← hR]; ring⟩

theorem poly_id (P : ℤ[X]) (hP : P.Monic) (n : ℕ) (hn : 1 < n) :
    ∃ a d : ℕ, 1 ≤ d ∧ ∃ Q R : ℤ[X], X ^ a * (X ^ d - 1) = P * Q + C (n : ℤ) * R := by
  haveI : Fact (1 < n) := ⟨hn⟩
  have hPm : (P.map (Int.castRingHom (ZMod n))).Monic := hP.map _
  haveI : Module.Finite (ZMod n) (AdjoinRoot (P.map (Int.castRingHom (ZMod n)))) :=
    (AdjoinRoot.powerBasis' hPm).finite
  haveI : Finite (AdjoinRoot (P.map (Int.castRingHom (ZMod n)))) := Module.finite_of_finite (ZMod n)
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ => (AdjoinRoot.root (P.map (Int.castRingHom (ZMod n)))) ^ m)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact of_lt P n a b h he
  · exact of_lt P n b a h he.symm

theorem unit_root {K : Type*} [Field K] [CharZero K] (PP : ValuationSubring K) (p : ℕ)
    (hp : p.Prime) (hv : PP.valuation (p : K) < 1) (P : ℤ[X]) (hP : P.Monic) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ α : K, α ∈ PP → (P.map (Int.castRingHom K)).eval α = 0 →
      PP.valuation α = 1 → PP.valuation (α ^ d - 1) < PP.valuation (p : K) := by
  obtain ⟨a, d, hd, Q, R, hid⟩ := poly_id P hP (p ^ 2) (Nat.one_lt_pow two_ne_zero hp.one_lt)
  refine ⟨d, hd, fun α hα hr hu => ?_⟩
  have h1 := congrArg (Polynomial.aeval α) hid
  have hP0 : Polynomial.aeval α P = 0 := by
    rw [Polynomial.aeval_def, algebraMap_int_eq, ← Polynomial.eval_map]; exact hr
  have hR : PP.valuation (Polynomial.aeval α R) ≤ 1 := by
    have e : Polynomial.aeval α R = ((Polynomial.aeval (⟨α, hα⟩ : PP) R : PP) : K) :=
      Polynomial.aeval_algebraMap_apply K (⟨α, hα⟩ : PP) R
    rw [e]; exact PP.valuation_le_one _
  simp only [map_mul, map_pow, map_sub, map_one, map_add, map_natCast, Polynomial.aeval_X,
    Polynomial.aeval_C, hP0, zero_mul, zero_add, Nat.cast_pow] at h1
  have h2 := congrArg PP.valuation h1
  simp only [map_mul, map_pow, hu, one_pow, one_mul] at h2
  have hp0 : 0 < PP.valuation (p : K) :=
    (Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  rw [h2]
  calc PP.valuation (p : K) ^ 2 * PP.valuation (Polynomial.aeval α R)
      ≤ PP.valuation (p : K) ^ 2 := mul_le_of_le_one_right' hR
    _ = PP.valuation (p : K) * PP.valuation (p : K) := pow_two _
    _ < PP.valuation (p : K) := mul_lt_of_lt_one_left hp0 hv

end UnitRootPowerCongruence
end G
end PadicSections
