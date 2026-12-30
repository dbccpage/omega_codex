import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.KummerNormalization
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

section FbGen

variable {k : Type} [Field k] {p : ℕ}

private theorem pow_prime_pow_mul_eq_self₂ {z : k} {n : ℕ} (h : z ^ (p ^ n) = z) (m : ℕ) :
    z ^ (p ^ (n * m)) = z := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

private theorem pow_char_pow_eq_of_mod_eq {z : k} {D : ℕ} (h : z ^ (p ^ D) = z) {a b : ℕ} (hab : a % D = b % D) :
    z ^ (p ^ a) = z ^ (p ^ b) := by
  have ha : z ^ (p ^ a) = z ^ (p ^ (a % D)) := by
    conv_lhs => rw [← Nat.div_add_mod a D, pow_add, pow_mul, pow_prime_pow_mul_eq_self₂ h]
  have hb : z ^ (p ^ b) = z ^ (p ^ (b % D)) := by
    conv_lhs => rw [← Nat.div_add_mod b D, pow_add, pow_mul, pow_prime_pow_mul_eq_self₂ h]
  rw [ha, hb, hab]

private theorem pow_char_pow_exponent_well_defined {d0 : ℕ} {be : ℕ → ℕ}
    (hc : ∀ D D', 0 < D → 0 < D' → d0 ∣ D → D ∣ D' → be D' % D = be D % D)
    {z : k} {D D' : ℕ} (hD : 0 < D) (hD' : 0 < D') (hd : d0 ∣ D) (hd' : d0 ∣ D')
    (hz : z ^ (p ^ D) = z) (hz' : z ^ (p ^ D') = z) : z ^ (p ^ be D) = z ^ (p ^ be D') := by
  have hE : 0 < D * D' := Nat.mul_pos hD hD'
  have h1 := hc D (D * D') hD hE hd (dvd_mul_right D D')
  have h2 := hc D' (D * D') hD' hE hd' (dvd_mul_left D' D)
  rw [← pow_char_pow_eq_of_mod_eq hz h1, pow_char_pow_eq_of_mod_eq hz' h2]

end FbGen

section FbCon

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

private theorem eq_of_pow_char_pow_eq (e : ℕ) {x y : k} (h : x ^ (p ^ e) = y ^ (p ^ e)) : x = y := by
  apply (iterateFrobenius k p e).injective
  simpa [iterateFrobenius_def] using h

theorem exists_ringEquiv_eq_compatible_frobenius_pow (hk : ∀ z : k, ∃ n : ℕ, 1 ≤ n ∧ z ^ (p ^ n) = z) (d0 : ℕ) (hd0 : 0 < d0)
    (be : ℕ → ℕ) (hc : ∀ D D', 0 < D → 0 < D' → d0 ∣ D → D ∣ D' → be D' % D = be D % D) :
    ∃ Fb : k ≃+* k, ∀ D : ℕ, 0 < D → d0 ∣ D → ∀ z : k, z ^ (p ^ D) = z → Fb z = z ^ (p ^ be D) := by
  classical
  have hp : p.Prime := Fact.out
  choose N hN1 hN using hk
  let Dz : k → ℕ := fun z => d0 * N z
  have hDz0 : ∀ z, 0 < Dz z := fun z => Nat.mul_pos hd0 (hN1 z)
  have hDzd : ∀ z, d0 ∣ Dz z := fun z => dvd_mul_right d0 _
  have hDzf : ∀ z, z ^ (p ^ Dz z) = z := fun z => by
    show z ^ (p ^ (d0 * N z)) = z
    rw [mul_comm]; exact pow_prime_pow_mul_eq_self₂ (hN z) d0
  let f : k → k := fun z => z ^ (p ^ be (Dz z))
  have spec : ∀ D, 0 < D → d0 ∣ D → ∀ z : k, z ^ (p ^ D) = z → f z = z ^ (p ^ be D) :=
    fun D hD hd z hz => pow_char_pow_exponent_well_defined hc (hDz0 z) hD (hDzd z) hd (hDzf z) hz
  have fx : ∀ x y : k, x ^ (p ^ (Dz x * Dz y)) = x := fun x y => pow_prime_pow_mul_eq_self₂ (hDzf x) _
  have fy : ∀ x y : k, y ^ (p ^ (Dz x * Dz y)) = y := fun x y => by
    rw [mul_comm]; exact pow_prime_pow_mul_eq_self₂ (hDzf y) _
  have posM : ∀ x y : k, 0 < Dz x * Dz y := fun x y => Nat.mul_pos (hDz0 x) (hDz0 y)
  have dvdM : ∀ x y : k, d0 ∣ Dz x * Dz y := fun x y => dvd_mul_of_dvd_left (hDzd x) _
  let F : k →+* k :=
    { toFun := f
      map_one' := by simp [f]
      map_zero' := by
        show (0 : k) ^ (p ^ be (Dz 0)) = 0
        exact zero_pow (pow_ne_zero _ hp.ne_zero)
      map_mul' := fun x y => by
        rw [spec _ (posM x y) (dvdM x y) (x * y) (by rw [mul_pow, fx, fy]),
          spec _ (posM x y) (dvdM x y) x (fx x y), spec _ (posM x y) (dvdM x y) y (fy x y), mul_pow]
      map_add' := fun x y => by
        rw [spec _ (posM x y) (dvdM x y) (x + y) (by rw [add_pow_char_pow, fx, fy]),
          spec _ (posM x y) (dvdM x y) x (fx x y), spec _ (posM x y) (dvdM x y) y (fy x y),
          add_pow_char_pow] }
  have hinj : Function.Injective F := fun x y h => by
    have h' : f x = f y := h
    rw [spec _ (posM x y) (dvdM x y) x (fx x y), spec _ (posM x y) (dvdM x y) y (fy x y)] at h'
    exact eq_of_pow_char_pow_eq _ h'
  have hsurj : Function.Surjective F := fun z => by
    let D := Dz z
    have hD : 0 < D := hDz0 z
    let r := be D % D
    have hr : r < D := Nat.mod_lt _ hD
    let w := z ^ (p ^ (D - r))
    have hw : w ^ (p ^ D) = w := by
      show (z ^ (p ^ (D - r))) ^ (p ^ D) = z ^ (p ^ (D - r))
      rw [← pow_mul, mul_comm, pow_mul, hDzf z]
    refine ⟨w, ?_⟩
    show f w = z
    rw [spec D hD (hDzd z) w hw]
    show (z ^ (p ^ (D - r))) ^ (p ^ be D) = z
    rw [← pow_mul, ← pow_add]
    have he : (D - r + be D) % D = 0 % D := by
      have h1 := Nat.div_add_mod (be D) D
      have h2 : D - r + be D = D * (be D / D + 1) := by
        show D - be D % D + be D = D * (be D / D + 1)
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [h2, Nat.mul_mod_right, Nat.zero_mod]
    rw [pow_char_pow_eq_of_mod_eq (hDzf z) he, pow_zero, pow_one]
  exact ⟨RingEquiv.ofBijective F ⟨hinj, hsurj⟩, fun D hD hd z hz => spec D hD hd z hz⟩

end FbCon

theorem frobeniusLimitAutomorphism_holds : FrobeniusLimitAutomorphism := by
  intro p hp ka K _ _ _ _ _ hK d0 be hc
  rcases Nat.eq_zero_or_pos d0 with h0 | hd0
  · refine ⟨RingEquiv.refl _, fun D hD hd => ?_⟩
    subst h0
    exact absurd (Nat.eq_zero_of_zero_dvd hd) hD.ne'
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HR.kF (K := K) p) p := ConstantFieldCharP.charP_constantField p
  refine exists_ringEquiv_eq_compatible_frobenius_pow (k := HR.kF (K := K) p) (fun z => ?_) d0 hd0 be hc
  obtain ⟨n, hn, hz⟩ := (ConstantFieldCharP.mem_constantField p).1 z.2
  exact ⟨n, hn, Subtype.ext (by simpa using hz)⟩

end GenusZeroPrimeToP
end G
end PadicSections
