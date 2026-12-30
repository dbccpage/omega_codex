import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.Layer

noncomputable section

namespace PadicSections
namespace G
namespace RtL_SepOf_Aut

open Classical

variable {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem pow_mul_id {x : k} {m : ℕ} (hx : x ^ p ^ m = x) (q : ℕ) : x ^ p ^ (m * q) = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem pow_mod {x : k} {m : ℕ} (hx : x ^ p ^ m = x) (i : ℕ) : x ^ p ^ i = x ^ p ^ (i % m) := by
  conv_lhs => rw [← Nat.div_add_mod i m, pow_add, pow_mul, pow_mul_id p hx]

theorem pow_modEq {x : k} {m i j : ℕ} (hx : x ^ p ^ m = x) (h : i ≡ j [MOD m]) : x ^ p ^ i = x ^ p ^ j := by
  rw [pow_mod p hx i, pow_mod p hx j, h]

def per (h : PadicSections.V.IsAlgebraicOverFiniteField k) (x : k) : ℕ := Nat.find (LayerFrobenius.exists_pow_prime_pow_eq_self₂ p h x)

theorem per_pos (h : PadicSections.V.IsAlgebraicOverFiniteField k) (x : k) : 1 ≤ per p h x := (Nat.find_spec (LayerFrobenius.exists_pow_prime_pow_eq_self₂ p h x)).1

theorem per_spec (h : PadicSections.V.IsAlgebraicOverFiniteField k) (x : k) : x ^ p ^ per p h x = x := (Nat.find_spec (LayerFrobenius.exists_pow_prime_pow_eq_self₂ p h x)).2

def cf (h : PadicSections.V.IsAlgebraicOverFiniteField k) (β : ℕ → ℕ) (x : k) : k := x ^ p ^ β (per p h x)

theorem compatibleFrobenius_eq_pow (h : PadicSections.V.IsAlgebraicOverFiniteField k) (β : ℕ → ℕ) (hβ : ∀ m m', 1 ≤ m → m ∣ m' → β m' ≡ β m [MOD m])
    (x : k) (m : ℕ) (hm : 1 ≤ m) (hx : x ^ p ^ m = x) : cf p h β x = x ^ p ^ β m := by
  unfold cf
  set m0 := per p h x
  have h0 : 1 ≤ m0 := per_pos p h x
  have hx0 : x ^ p ^ m0 = x := per_spec p h x
  have hL : 1 ≤ m0 * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have e1 : x ^ p ^ β (m0 * m) = x ^ p ^ β m0 := pow_modEq p hx0 (hβ m0 (m0 * m) h0 (dvd_mul_right _ _))
  have e2 : x ^ p ^ β (m0 * m) = x ^ p ^ β m := pow_modEq p hx (hβ m (m0 * m) hm (dvd_mul_left _ _))
  rw [← e1, e2]

theorem compatibleFrobenius_add (h : PadicSections.V.IsAlgebraicOverFiniteField k) (β : ℕ → ℕ) (hβ : ∀ m m', 1 ≤ m → m ∣ m' → β m' ≡ β m [MOD m]) (x y : k) :
    cf p h β (x + y) = cf p h β x + cf p h β y := by
  set m := per p h x * per p h y
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := per_pos p h x; omega) (by have := per_pos p h y; omega))
  have hx : x ^ p ^ m = x := pow_mul_id p (per_spec p h x) _
  have hy : y ^ p ^ m = y := by
    show y ^ p ^ (per p h x * per p h y) = y
    rw [mul_comm]; exact pow_mul_id p (per_spec p h y) _
  have hxy : (x + y) ^ p ^ m = x + y := by rw [add_pow_char_pow, hx, hy]
  rw [compatibleFrobenius_eq_pow p h β hβ _ m hm hx, compatibleFrobenius_eq_pow p h β hβ _ m hm hy, compatibleFrobenius_eq_pow p h β hβ _ m hm hxy, add_pow_char_pow]

theorem compatibleFrobenius_mul (h : PadicSections.V.IsAlgebraicOverFiniteField k) (β : ℕ → ℕ) (hβ : ∀ m m', 1 ≤ m → m ∣ m' → β m' ≡ β m [MOD m]) (x y : k) :
    cf p h β (x * y) = cf p h β x * cf p h β y := by
  set m := per p h x * per p h y
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := per_pos p h x; omega) (by have := per_pos p h y; omega))
  have hx : x ^ p ^ m = x := pow_mul_id p (per_spec p h x) _
  have hy : y ^ p ^ m = y := by
    show y ^ p ^ (per p h x * per p h y) = y
    rw [mul_comm]; exact pow_mul_id p (per_spec p h y) _
  have hxy : (x * y) ^ p ^ m = x * y := by rw [mul_pow, hx, hy]
  rw [compatibleFrobenius_eq_pow p h β hβ _ m hm hx, compatibleFrobenius_eq_pow p h β hβ _ m hm hy, compatibleFrobenius_eq_pow p h β hβ _ m hm hxy, mul_pow]

theorem aut (h : PadicSections.V.IsAlgebraicOverFiniteField k) (β : ℕ → ℕ) (hβ : ∀ m m', 1 ≤ m → m ∣ m' → β m' ≡ β m [MOD m]) :
    ∃ c : k ≃+* k, ∀ (x : k) (m : ℕ), 1 ≤ m → x ^ p ^ m = x → c x = x ^ p ^ β m := by
  have h1 : (1 : k) ^ p ^ 1 = 1 := one_pow _
  have h0 : (0 : k) ^ p ^ 1 = 0 := zero_pow (pow_ne_zero _ hp.out.ne_zero)
  let f : k →+* k :=
    { toFun := cf p h β
      map_one' := by rw [compatibleFrobenius_eq_pow p h β hβ 1 1 le_rfl h1, one_pow]
      map_mul' := compatibleFrobenius_mul p h β hβ
      map_zero' := by rw [compatibleFrobenius_eq_pow p h β hβ 0 1 le_rfl h0, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
      map_add' := compatibleFrobenius_add p h β hβ }
  have hinj : Function.Injective f := f.injective
  have hsurj : Function.Surjective f := by
    intro y
    set m := per p h y
    have hm : 1 ≤ m := per_pos p h y
    have hy : y ^ p ^ m = y := per_spec p h y
    refine ⟨y ^ p ^ (m - β m % m), ?_⟩
    have hx : (y ^ p ^ (m - β m % m)) ^ p ^ m = y ^ p ^ (m - β m % m) := by
      rw [← pow_mul, ← pow_add, add_comm, pow_add, pow_mul, hy]
    show cf p h β _ = y
    rw [compatibleFrobenius_eq_pow p h β hβ _ m hm hx, ← pow_mul, ← pow_add]
    have hlt : β m % m < m := Nat.mod_lt _ (by omega)
    have : m - β m % m + β m ≡ 0 [MOD m] := by
      have e : m - β m % m + β m = m + m * (β m / m) := by
        have := Nat.div_add_mod (β m) m
        omega
      rw [e]
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    rw [pow_modEq p hy this, pow_zero, pow_one]
  refine ⟨RingEquiv.ofBijective f ⟨hinj, hsurj⟩, fun x m hm hx => ?_⟩
  exact compatibleFrobenius_eq_pow p h β hβ x m hm hx

end RtL_SepOf_Aut
end G
end PadicSections
