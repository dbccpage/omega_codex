import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.PowerBasisExpansion

noncomputable section
namespace PadicSections
namespace G

section Inv
variable {L M Γ : Type} [Field L] [Field M] [Algebra L M] [LinearOrderedCommGroupWithZero Γ]

theorem aRes5H4_pow (v : Valuation M Γ) {l : ℕ} {y : M} {γ : Γ} (hγ0 : γ ≠ 0) {m : ℤ}
    (hm : v y ^ l = γ ^ m) (n : ℤ) (k : ℕ) :
    (γ ^ n * v y ^ k) ^ l = γ ^ (n * l + m * k) := by
  rw [mul_pow, ← pow_mul, mul_comm k l, pow_mul, hm, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, ← zpow_add₀ hγ0]

theorem aRes5H4_ne (v : Valuation M Γ) {l : ℕ} (hl : l.Prime) {y : M} {γ : Γ} (hγ0 : γ ≠ 0)
    (hγ1 : γ < 1) {m : ℤ} (hm : v y ^ l = γ ^ m) (hlm : ¬ (l : ℤ) ∣ m) {i j : ℕ} (hi : i < l)
    (hj : j < l) (hij : i ≠ j) (ni nj : ℤ) : γ ^ ni * v y ^ i ≠ γ ^ nj * v y ^ j := by
  intro h
  have h2 := congrArg (fun x => x ^ l) h
  simp only [aRes5H4_pow v hγ0 hm] at h2
  have he := zpow_injective_of_lt_one hγ0 hγ1 h2
  have hd : (l : ℤ) ∣ m * ((j : ℤ) - i) := ⟨ni - nj, by linarith⟩
  have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hp.dvd_or_dvd hd with h3 | h3
  · exact hlm h3
  · have habs : |(j : ℤ) - i| < l := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h3 habs
    omega

theorem aRes5H4_inv (v : Valuation M Γ) {l : ℕ} (hl : l.Prime) {y : M} {f : L}
    (hy : y ^ l = algebraMap L M f) {γ : Γ} (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    (hc : ∀ c : L, c ≠ 0 → ∃ n : ℤ, v (algebraMap L M c) = γ ^ n) {m : ℤ} (hm : v y ^ l = γ ^ m)
    (hlm : ¬ (l : ℤ) ∣ m) (σ : M →+* M) (hσ : ∀ c : L, σ (algebraMap L M c) = algebraMap L M c)
    {ζ : M} (hσy : σ y = ζ * y) (hζ : v ζ = 1) {a : M} (ha : a ∈ IntermediateField.adjoin L {y}) :
    v (σ a) ≤ 1 ↔ v a ≤ 1 := by
  obtain ⟨d, c, hd, rfl⟩ := aRes5H3_rep hl.pos hy ha
  have hval : ∀ i : Fin d, c i ≠ 0 → ∃ n : ℤ,
      v (algebraMap L M (c i) * y ^ (i : ℕ)) = γ ^ n * v y ^ (i : ℕ) := by
    intro i hi
    obtain ⟨n, hn⟩ := hc (c i) hi
    exact ⟨n, by rw [map_mul, map_pow, hn]⟩
  have hdist : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ j ∈ (Finset.univ : Finset (Fin d)), i ≠ j →
      algebraMap L M (c i) * y ^ (i : ℕ) ≠ 0 → algebraMap L M (c j) * y ^ (j : ℕ) ≠ 0 →
      v (algebraMap L M (c i) * y ^ (i : ℕ)) ≠ v (algebraMap L M (c j) * y ^ (j : ℕ)) := by
    intro i _ j _ hij hi0 hj0
    have hci : c i ≠ 0 := by rintro h0; apply hi0; simp [h0]
    have hcj : c j ≠ 0 := by rintro h0; apply hj0; simp [h0]
    obtain ⟨ni, hni⟩ := hval i hci
    obtain ⟨nj, hnj⟩ := hval j hcj
    rw [hni, hnj]
    exact aRes5H4_ne v hl hγ0 hγ1 hm hlm (lt_of_lt_of_le i.2 hd) (lt_of_lt_of_le j.2 hd)
      (fun h => hij (Fin.ext h)) ni nj
  have hterm : ∀ i : Fin d, σ (algebraMap L M (c i) * y ^ (i : ℕ)) =
      algebraMap L M (c i) * (ζ * y) ^ (i : ℕ) := by
    intro i; rw [map_mul, map_pow, hσ, hσy]
  have hvt : ∀ i : Fin d, v (algebraMap L M (c i) * (ζ * y) ^ (i : ℕ)) =
      v (algebraMap L M (c i) * y ^ (i : ℕ)) := by
    intro i; rw [mul_pow, map_mul, map_mul, map_mul, map_pow, map_pow, hζ, one_pow, one_mul]
  have hdist' : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ j ∈ (Finset.univ : Finset (Fin d)), i ≠ j →
      algebraMap L M (c i) * (ζ * y) ^ (i : ℕ) ≠ 0 → algebraMap L M (c j) * (ζ * y) ^ (j : ℕ) ≠ 0 →
      v (algebraMap L M (c i) * (ζ * y) ^ (i : ℕ)) ≠ v (algebraMap L M (c j) * (ζ * y) ^ (j : ℕ)) := by
    intro i hi j hj hij hi0 hj0
    rw [hvt, hvt]
    refine hdist i hi j hj hij ?_ ?_
    · intro h0; apply hi0; rw [← (Valuation.zero_iff v), hvt, h0, map_zero]
    · intro h0; apply hj0; rw [← (Valuation.zero_iff v), hvt, h0, map_zero]
  rw [map_sum]
  simp only [hterm]
  rw [aRes5H3_sum_le v _ _ hdist', aRes5H3_sum_le v _ _ hdist]
  simp only [hvt]

end Inv

end G
end PadicSections
end
