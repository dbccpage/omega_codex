import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.ArtinSchreierCase

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem algEquiv_pow_apply_eq_pow_pow (σ : A ≃ₐ[E] A) {ζ : A} {u : ℕ} (h : σ ζ = ζ ^ u) :
    ∀ j : ℕ, (σ ^ j) ζ = ζ ^ (u ^ j)
  | 0 => by simp
  | j + 1 => by
      rw [algEquiv_pow_succ_apply, algEquiv_pow_apply_eq_pow_pow σ h j, map_pow, h, ← pow_mul, pow_succ,
        mul_comm u]

theorem map_primitiveRoot_eq_self_of_pow_eq_one {σ : A ≃ₐ[E] A} {q : ℕ} (hqp : q.Prime) (hq : σ ^ q = 1) {ζ : A}
    (hζ : IsPrimitiveRoot ζ q) : σ ζ = ζ := by
  have : NeZero q := ⟨hqp.ne_zero⟩
  have : Fact q.Prime := ⟨hqp⟩
  have h1 : (σ ζ) ^ q = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨u, -, hu⟩ := hζ.eq_pow_of_pow_eq_one h1
  have h2 := algEquiv_pow_apply_eq_pow_pow σ hu.symm q
  rw [hq, AlgEquiv.one_apply] at h2
  have hmod : u ^ q % q = u % q := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    exact ZMod.pow_card _
  have hred : ∀ n : ℕ, ζ ^ n = ζ ^ (n % q) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n q, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rw [← hu, hred u, ← hmod, ← hred, ← h2]

theorem map_rootOfUnity_eq_self_of_primitiveRoot {σ : A ≃ₐ[E] A} {q : ℕ} [NeZero q] {ζ : A} (hζ : IsPrimitiveRoot ζ q)
    (hf : σ ζ = ζ) {x : A} (hx : x ^ q = 1) : σ x = x := by
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, hf]

theorem i_fix (p : ℕ) [NeZero p] [CharP A p] [IsAlgClosed A] {σ : A ≃ₐ[E] A}
    (hq : σ ^ 2 = 1) {i : A} (hi : i ^ 2 = -1) : σ i = i := by
  by_contra hne
  have hsi : σ i = -i := by
    have h0 : (σ i - i) * (σ i + i) = 0 := by
      have : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
      linear_combination this - hi
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linear_combination h
  obtain ⟨s, t, hst⟩ := CharP.sq_add_sq A p (-1)
  push_cast at hst
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((s : A) + t * i) (by norm_num : 0 < 2)
  have hss : σ (σ w) = w := by
    rw [← AlgEquiv.mul_apply, ← pow_two, hq, AlgEquiv.one_apply]
  have hn : σ (w * σ w) = w * σ w := by rw [map_mul, hss, mul_comm]
  have hn2 : (w * σ w) ^ 2 = -1 := by
    have : (σ w) ^ 2 = (s : A) - t * i := by
      rw [← map_pow, hw, map_add, map_mul, map_natCast, map_natCast, hsi]
      ring
    rw [mul_pow, hw, this]
    linear_combination hst - (t : A) ^ 2 * hi
  have h0 : (w * σ w - i) * (w * σ w + i) = 0 := by linear_combination hn2 - hi
  rcases mul_eq_zero.1 h0 with h | h
  · have e : w * σ w = i := sub_eq_zero.1 h
    rw [e] at hn
    exact hne hn
  · have e : w * σ w = -i := by linear_combination h
    rw [e, map_neg] at hn
    exact hne (neg_inj.1 hn)

end G
end PadicSections
