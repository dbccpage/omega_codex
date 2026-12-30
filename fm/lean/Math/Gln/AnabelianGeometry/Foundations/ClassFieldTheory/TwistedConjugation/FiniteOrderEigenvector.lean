import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.RootsOfUnityOrbits

namespace PadicSections
namespace G

section
variable {E A : Type} [Field E] [Field A] [Algebra E A]

private theorem apply_lagrange_resolvent_eq_pow_mul (g : GaloisClosureAutGroup E A) {n : ℕ} {z η b : A} (hzη : z * η = 1)
    (hη : η ^ (n + 1) = 1) (hgη : g η = η) (hb : (g ^ (n + 1)) b = b) (k : ℕ) :
    g (∑ i ∈ Finset.range (n + 1), η ^ (k * i) * (g ^ i) b) =
      z ^ k * ∑ i ∈ Finset.range (n + 1), η ^ (k * i) * (g ^ i) b := by
  rw [map_sum, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [map_mul, map_pow, hgη]
  have hgi : ∀ i : ℕ, g ((g ^ i) b) = (g ^ (i + 1)) b := fun i => by
    rw [pow_succ', AlgEquiv.mul_apply]
  simp only [hgi, hb, pow_zero, mul_zero, one_mul]
  have hkn : η ^ (k * n) = z ^ k := by
    have e : η ^ (k * n) * η ^ k = 1 := by
      rw [← pow_add, show k * n + k = k * (n + 1) by ring, pow_mul', hη, one_pow]
    calc η ^ (k * n) = η ^ (k * n) * (z * η) ^ k := by rw [hzη, one_pow, mul_one]
      _ = (η ^ (k * n) * η ^ k) * z ^ k := by rw [mul_pow]; ring
      _ = z ^ k := by rw [e, one_mul]
  rw [hkn, AlgEquiv.one_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : z ^ k * η ^ (k * (i + 1)) = η ^ (k * i) := by
    rw [show k * (i + 1) = k * i + k by ring, pow_add]
    calc z ^ k * (η ^ (k * i) * η ^ k) = η ^ (k * i) * (z * η) ^ k := by rw [mul_pow]; ring
      _ = η ^ (k * i) := by rw [hzη, one_pow, mul_one]
  rw [← mul_assoc, e2]

private theorem sum_sum_primitiveRoot_pow_mul_eq_card_mul {n : ℕ} {η : A} (hη : IsPrimitiveRoot η (n + 1)) (v : ℕ → A) :
    ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), η ^ (k * i) * v i =
      ((n + 1 : ℕ) : A) * v 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [mul_zero, pow_zero, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro i hi hi0
    rw [← Finset.sum_mul]
    have hne : η ^ i ≠ 1 := hη.pow_ne_one_of_pos_of_lt hi0 (Finset.mem_range.mp hi)
    have e : ∀ k : ℕ, η ^ (k * i) = (η ^ i) ^ k := fun k => by rw [← pow_mul, mul_comm]
    have hs : ∑ k ∈ Finset.range (n + 1), η ^ (k * i) = 0 := by
      simp only [e]
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow, sub_self,
        zero_div]
    rw [hs, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

theorem exists_eigenvector_root_of_unity_ne_one (g : GaloisClosureAutGroup E A) {m : ℕ} {z : A} (hz : IsPrimitiveRoot z m) (hgz : g z = z)
    (hm : (m : A) ≠ 0) {b : A} (hb : (g ^ m) b = b) (hgb : g b ≠ b) :
    ∃ θ ν : A, θ ≠ 0 ∧ ν ≠ 1 ∧ ν ^ m = 1 ∧ g θ = ν * θ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 :=
    ⟨m - 1, by have : m ≠ 0 := fun h => hm (by rw [h, Nat.cast_zero]); omega⟩
  have hz0 : z ≠ 0 := hz.ne_zero (Nat.succ_ne_zero n)
  set η := z⁻¹ with hηd
  have hzη : z * η = 1 := mul_inv_cancel₀ hz0
  have hηp : IsPrimitiveRoot η (n + 1) := hz.inv
  have hgη : g η = η := by rw [hηd, map_inv₀, hgz]
  let θ : ℕ → A := fun k => ∑ i ∈ Finset.range (n + 1), η ^ (k * i) * (g ^ i) b
  have heig : ∀ k, g (θ k) = z ^ k * θ k := apply_lagrange_resolvent_eq_pow_mul g hzη hηp.pow_eq_one hgη hb
  by_contra hno
  have hall : ∀ k ∈ Finset.range (n + 1), k ≠ 0 → θ k = 0 := by
    intro k hk hk0
    by_contra hθ
    exact hno ⟨θ k, z ^ k, hθ, hz.pow_ne_one_of_pos_of_lt hk0 (Finset.mem_range.mp hk),
      by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow], heig k⟩
  have hsum : ∑ k ∈ Finset.range (n + 1), θ k = θ 0 :=
    Finset.sum_eq_single 0 hall (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h)
  have horth := sum_sum_primitiveRoot_pow_mul_eq_card_mul hηp (fun i => (g ^ i) b)
  change ∑ k ∈ Finset.range (n + 1), θ k = _ at horth
  rw [hsum, pow_zero, AlgEquiv.one_apply] at horth
  have h0 := heig 0
  rw [pow_zero, one_mul, horth, map_mul, map_natCast] at h0
  exact hgb (mul_left_cancel₀ hm h0)

end

end G
end PadicSections
