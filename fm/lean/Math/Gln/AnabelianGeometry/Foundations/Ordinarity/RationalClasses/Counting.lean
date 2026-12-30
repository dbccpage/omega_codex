import Mathlib

universe u v

namespace PadicSections
namespace O

open Polynomial

theorem card_pow_prime_pow_eq_self {k : Type u} [Field k] [IsAlgClosed k] (q s : ℕ) [CharP k q]
    (hq : q.Prime) (hs : 0 < s) : Nat.card {c : k // c ^ (q ^ s) = c} = q ^ s := by
  have hQ : 1 < q ^ s := Nat.one_lt_pow hs.ne' hq.one_lt
  have hp0 : (X ^ (q ^ s) - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hQ
  have e : {c : k // c ^ (q ^ s) = c} ≃ ((X ^ (q ^ s) - X : k[X]).rootSet k) :=
    Equiv.subtypeEquivRight fun c => by
      rw [Polynomial.mem_rootSet]
      simp [hp0, sub_eq_zero]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree (galois_poly_separable q (q ^ s) (dvd_pow_self q hs.ne'))
      (by rw [Algebra.algebraMap_self, Polynomial.map_id]; exact IsAlgClosed.splits _),
    FiniteField.X_pow_card_sub_X_natDegree_eq k hQ]

theorem card_fixed_semilinear_eq_pow {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    (Q n : ℕ) (b : Module.Basis (Fin n) k V) (φ : V →+ V)
    (hφ : ∀ (c : k) (w : V), φ (c • w) = c ^ Q • φ w) (hb : ∀ i, φ (b i) = b i) :
    Nat.card {w : V // φ w = w} = Nat.card {c : k // c ^ Q = c} ^ n := by
  have key : ∀ c : Fin n → k, φ (∑ i, c i • b i) = ∑ i, c i ^ Q • b i := fun c => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hφ, hb]
  have hrep : ∀ w : V, φ w = w → ∀ i, b.repr w i ^ Q = b.repr w i := fun w hw i => by
    have h1 := congrArg (fun x => b.repr x i) hw
    rw [← b.sum_repr w, key, b.repr_sum_self] at h1
    rw [b.repr_sum_self] at h1
    exact h1
  let e : {w : V // φ w = w} ≃ (Fin n → {c : k // c ^ Q = c}) :=
    { toFun := fun w i => ⟨b.repr w.1 i, hrep w.1 w.2 i⟩
      invFun := fun c => ⟨∑ i, (c i : k) • b i, by
        rw [key]; exact Finset.sum_congr rfl fun i _ => by rw [(c i).2]⟩
      left_inv := fun w => Subtype.ext (b.sum_repr w.1)
      right_inv := fun c => funext fun i => Subtype.ext (by
        simp only
        rw [b.repr_sum_self]) }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]

theorem card_eq_card_mul_of_card_fiber {Z S : Type u} [Finite Z] (ρ : Z → S) (hρ : Function.Surjective ρ)
    (m : ℕ) (exists_place_above₆ : ∀ E, Nat.card {z // ρ z = E} = m) : Nat.card Z = Nat.card S * m := by
  have : Finite S := Finite.of_surjective ρ hρ
  have : Fintype S := Fintype.ofFinite S
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv ρ), Nat.card_sigma]
  simp only [exists_place_above₆, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end O
end PadicSections
