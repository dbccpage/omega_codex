import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CyclotomicExtensions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclotomicCharacterImage

theorem pow_root {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain S] (φ : S →ₐ[R] S)
    (Q : Ideal S) (q : ℕ) (H : ∀ x, φ x - x ^ q ∈ Q) {ζ : S} {m : ℕ} (hζ : ζ ^ m = 1) (hk' : (m : S) ∉ Q) :
    φ ζ = ζ ^ q := by
  have hm : m ≠ 0 := by rintro rfl; exact hk' (by simp)
  obtain ⟨k, hk, hζ⟩ := IsPrimitiveRoot.exists_pos hζ hm
  have hk' : ↑k ∉ Q := fun h ↦ hk' (Q.mem_of_dvd (Nat.cast_dvd_cast (hζ.2 m ‹_›)) h)
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := φ ζ) (by rw [← map_pow, hζ.1, map_one])
  have (j : _) : 1 - ζ ^ ((q + k - i) * j) ∈ Q := by
    rw [← Ideal.mul_unit_mem_iff_mem _ ((hζ.isUnit NeZero.out).pow (i * j)),
      sub_mul, one_mul, ← pow_add, ← add_mul, tsub_add_cancel_of_le (by linarith), add_mul,
        pow_add, pow_mul _ k, hζ.1, one_pow, mul_one, pow_mul, e, ← map_pow, mul_comm, pow_mul]
    exact H _
  have h₁ := sum_mem (t := Finset.range k) fun j _ ↦ this j
  have h₂ := geom_sum_mul (ζ ^ (q + k - i)) k
  rw [pow_right_comm, hζ.1, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at h₂
  rcases h₂ with h₂ | h₂
  · simp [h₂, pow_mul, hk'] at h₁
  replace h₂ := congr($h₂ * ζ ^ i)
  rw [one_mul, ← pow_add, tsub_add_cancel_of_le (by linarith), pow_add, hζ.1, mul_one] at h₂
  rw [h₂, e]

end GeneralLinearForms.Proofs₂.CyclotomicCharacterImage
