import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly

namespace ArtinGaloisProofs.GrunwaldWangCharacter

theorem fix_of_cyc (p : ℕ) [Fact p.Prime] (n : ℕ) (σ : GQ)
    (hσ : (p : ℤ_[p]) ^ n ∣ ((cyclotomicCharacter Qb p (MulSemiringAction.toRingAut GQ Qb σ) : ℤ_[p]) - 1))
    (ζ : Qb) (hζ : ζ ^ p ^ n = 1) : σ ζ = ζ := by
  have h := cyclotomicCharacter.spec p (L := Qb) (MulSemiringAction.toRingAut GQ Qb σ) ζ hζ
  have h1 : PadicInt.toZModPow n ((cyclotomicCharacter Qb p (MulSemiringAction.toRingAut GQ Qb σ) : ℤ_[p])) = 1 := by
    obtain ⟨c, hc⟩ := hσ
    have e : ((cyclotomicCharacter Qb p (MulSemiringAction.toRingAut GQ Qb σ) : ℤ_[p])) = 1 + (p : ℤ_[p]) ^ n * c := by
      rw [← hc]; ring
    rw [e, map_add, map_one, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]
  rw [h1] at h
  change σ ζ = ζ ^ (1 : ZMod (p ^ n)).val at h
  rw [h, ZMod.val_one_eq_one_mod]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, pow_one] at hζ ⊢
    simp [hζ]
  · have : 1 < p ^ n := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
    rw [Nat.one_mod_eq_one.2 this.ne', pow_one]

theorem inertia_fix_root {v : QPlace} {p n : ℕ} (hp : p.Prime) (hv : v.char ≠ p) {σ : GQ} (hσ : σ ∈ v.I)
    {y c : Qb} (hy : y ^ p ^ n = c) (hσc : σ c = c) (hc : UnitAt v c) : σ y = y := by
  set m := p ^ n with hm
  have hm0 : 0 < m := pow_pos hp.pos n
  obtain ⟨hc0, ⟨a, b, hb, e⟩, ⟨a', b', hb', e'⟩⟩ := hc
  have hy0 : y ≠ 0 := by rintro rfl; exact hc0 (by rw [← hy, zero_pow hm0.ne'])
  set ζ : Qb := σ y / y with hζdef
  have hσy : σ y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
  have hζm : ζ ^ m = 1 := by
    rw [hζdef, div_pow, ← map_pow, hy, hσc, div_self hc0]
  have intOf : ∀ x : Qb, ∀ w : AlgebraicIntegers₃, x ^ m = (w : Qb) → IsIntegral ℤ x := fun x w h =>
    IsIntegral.of_pow hm0 (h ▸ w.2)
  have hz : IsIntegral ℤ (y * b) := intOf _ (a * b ^ (m - 1)) (by
    rw [mul_pow, hy]
    have e2 : (b : Qb) ^ m = b * b ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    push_cast
    rw [e2, ← mul_assoc, e])
  have hz' : IsIntegral ℤ (y⁻¹ * b') := intOf _ (a' * b' ^ (m - 1)) (by
    rw [mul_pow, inv_pow, hy]
    have e2 : (b' : Qb) ^ m = b' * b' ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    push_cast
    rw [e2, ← mul_assoc, e'])
  have hζi : IsIntegral ℤ ζ := intOf _ 1 (by rw [hζm]; simp)
  let z : AlgebraicIntegers₃ := ⟨y * b, hz⟩
  let z' : AlgebraicIntegers₃ := ⟨y⁻¹ * b', hz'⟩
  let ζZ : AlgebraicIntegers₃ := ⟨ζ, hζi⟩
  have hzz' : z * z' = b * b' := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul]
    show y * b * (y⁻¹ * b') = (b : Qb) * b'
    field_simp
  have hzv : z ∉ v.ideal := by
    intro h
    have : b * b' ∈ v.ideal := hzz' ▸ v.ideal.mul_mem_right z' h
    rcases v.isMaximal.isPrime.mem_or_mem this with h1 | h1
    exacts [hb h1, hb' h1]
  have hI : ∀ x : AlgebraicIntegers₃, σ • x - x ∈ v.ideal := fun x => hσ x
  have hsz : ((σ • z : AlgebraicIntegers₃) : Qb) = ζ * y * σ b := by
    show σ (y * b) = _
    rw [map_mul, hσy]
  have hsb : ((σ • b : AlgebraicIntegers₃) : Qb) = σ b := rfl
  have key : z * b * (ζZ - 1) = b * (σ • z - z) - ζZ * z * (σ • b - b) := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul, map_sub, map_one]
    rw [show algebraMap AlgebraicIntegers₃ Qb (σ • z) = ζ * y * σ b from hsz, show algebraMap AlgebraicIntegers₃ Qb (σ • b) = σ b from rfl]
    show y * b * b * (ζ - 1) = b * (ζ * y * σ b - y * b) - ζ * (y * b) * (σ b - b)
    ring
  have hmem : z * b * (ζZ - 1) ∈ v.ideal := by
    rw [key]
    exact v.ideal.sub_mem (v.ideal.mul_mem_left _ (hI z)) (v.ideal.mul_mem_left _ (hI b))
  have hζ1 : ζZ - 1 ∈ v.ideal := by
    rcases v.isMaximal.isPrime.mem_or_mem hmem with h1 | h1
    · rcases v.isMaximal.isPrime.mem_or_mem h1 with h2 | h2
      exacts [absurd h2 hzv, absurd h2 hb]
    · exact h1
  by_contra hne
  have hζne : ζ ≠ 1 := fun h => hne (by rw [hσy, h, one_mul])
  have hsum : ∑ i ∈ Finset.range m, ζZ ^ i = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_sum, map_pow, map_zero]
    show ∑ i ∈ Finset.range m, ζ ^ i = 0
    rw [geom_sum_eq hζne, hζm, sub_self, zero_div]
  have hmv : ((m : ℕ) : AlgebraicIntegers₃) ∈ v.ideal := by
    have h2 : ∑ i ∈ Finset.range m, (ζZ ^ i - 1) ∈ v.ideal := by
      refine v.ideal.sum_mem fun i _ => ?_
      have := sub_dvd_pow_sub_pow ζZ 1 i
      rw [one_pow] at this
      obtain ⟨q, hq⟩ := this
      rw [hq]; exact v.ideal.mul_mem_right _ hζ1
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, zero_sub, neg_mem_iff] at h2
    simpa using h2
  rw [QPlace.natCast_mem_iff] at hmv
  exact hv ((Nat.prime_dvd_prime_iff_eq v.char_prime hp).1 (v.char_prime.dvd_of_dvd_pow hmv))

end ArtinGaloisProofs.GrunwaldWangCharacter
