import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.FrobeniusFixedField

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusExponentCompatibility

open HE

variable {K : Type} [Field K] {p : ℕ}

theorem prim [hp : Fact p.Prime] [CharP (Cl K) p] {a : ℕ} (ha : 0 < a) :
    ∃ ze : Cl K, IsPrimitiveRoot ze (p ^ a - 1) := by
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.out.pos
  haveI : NeZero (((p ^ a - 1 : ℕ)) : Cl K) := by
    refine ⟨fun h => ?_⟩
    rw [CharP.cast_eq_zero_iff (Cl K) p] at h
    have h2 : p ∣ p ^ a := dvd_pow_self p ha.ne'
    have h3 := (Nat.dvd_sub_iff_right h1 h2).1 h
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 h3)
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (Cl K) (p ^ a - 1)

theorem prim_fix {ze : Cl K} {a : ℕ} (hp : 0 < p) (h : IsPrimitiveRoot ze (p ^ a - 1)) :
    ze ^ (p ^ a) = ze := by
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp
  conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, h.pow_eq_one, one_mul]

theorem j_unique [hp : Fact p.Prime] [CharP (Cl K) p] {a j j' : ℕ} (hj : j < a) (hj' : j' < a)
    (h : ∀ x : Cl K, x ^ (p ^ a) = x → x ^ (p ^ j) = x ^ (p ^ j')) : j = j' := by
  have ha : 0 < a := by omega
  obtain ⟨ze, hze⟩ := prim (K := K) (p := p) ha
  by_cases ha1 : a = 1
  · omega
  have hlt : ∀ i, i < a → p ^ i < p ^ a - 1 := by
    intro i hi
    have h2 : p ^ i ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
    have h3 : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
    have h4 : 2 ≤ p ^ (a - 1) := by
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
    have h5 : 2 ≤ p := hp.out.two_le
    have h6 : p ^ (a - 1) * 2 ≤ p ^ (a - 1) * p := Nat.mul_le_mul_left _ h5
    omega
  have := hze.pow_inj (hlt j hj) (hlt j' hj') (h ze (prim_fix hp.out.pos hze))
  exact Nat.pow_right_injective hp.out.two_le this

theorem fix_of_dvd {x : Cl K} {a a' : ℕ} (hd : a ∣ a') (hx : x ^ (p ^ a) = x) : x ^ (p ^ a') = x := by
  obtain ⟨k, rfl⟩ := hd
  exact pow_pow_mul_eq_self_of_pow_pow_eq_self hx k

theorem frobenius_exponent_mod_compat [Fact p.Prime] [CharP (Cl K) p] {si : Cl K → Cl K} {a a' j j' : ℕ} (ha : 0 < a)
    (hd : a ∣ a') (hj : j < a)
    (h : ∀ x : Cl K, x ^ (p ^ a) = x → si x = x ^ (p ^ j))
    (h' : ∀ x : Cl K, x ^ (p ^ a') = x → si x = x ^ (p ^ j')) : j' % a = j := by
  refine j_unique (K := K) (Nat.mod_lt _ ha) hj fun x hx => ?_
  rw [← TwistFrobeniusPower.pow_mod_exp hx, ← h' x (fix_of_dvd hd hx), h x hx]

end FrobeniusExponentCompatibility
end G
end PadicSections
