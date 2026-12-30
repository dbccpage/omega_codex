import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.Statement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

theorem coprimalityContradiction_holds : CoprimalityContradiction := by
  intro l G _ A Z Nz Pp q m p hp hAZ hcop hIL hIr
  set e : ℤ[X] := X ^ l ^ m - 1 with he
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨d1, hd1M, hd1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨d2, hd2M, hd2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = IsLocalization.integerNormalization (nonZeroDivisors ℤ) a := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = IsLocalization.integerNormalization (nonZeroDivisors ℤ) b := ⟨_, rfl⟩
  rw [← ha1] at hd1
  rw [← hb1] at hd2
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℤ, c0 = d1 * d2 := ⟨_, rfl⟩
  have hc00 : c0 ≠ 0 := by rw [hc0]; exact mul_ne_zero (nonZeroDivisors.ne_zero hd1M) (nonZeroDivisors.ne_zero hd2M)
  have ha' : a1.map (Int.castRingHom ℚ) = C (d1 : ℚ) * a := by
    rw [← algebraMap_int_eq, hd1, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
  have hb' : b1.map (Int.castRingHom ℚ) = C (d2 : ℚ) * b := by
    rw [← algebraMap_int_eq, hd2, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
  have hbez : C d2 * a1 * Pp.comp q + C d1 * b1 * e = C c0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    simp only [Polynomial.map_add, Polynomial.map_mul, ha', hb', he, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eq_intCast, hc0, Int.cast_mul, Polynomial.map_intCast,
      Polynomial.C_eq_intCast]
    linear_combination ((d1 : ℚ[X]) * (d2 : ℚ[X])) * hab
  have hop : ∀ y : G, Polynomial.aeval Z (C d2 * a1) (Polynomial.aeval Z (Pp.comp q) y) +
      Polynomial.aeval Z (C d1 * b1) (Polynomial.aeval Z e y) = c0 • y := by
    intro y
    have h := congrArg (fun t => Polynomial.aeval Z t y) hbez
    simp only [map_add, LinearMap.add_apply] at h
    rw [map_mul (Polynomial.aeval Z) (C d2 * a1), map_mul (Polynomial.aeval Z) (C d1 * b1), Module.End.mul_apply,
      Module.End.mul_apply] at h
    rw [h]
    simp
  obtain ⟨c, hc⟩ := hIL
  obtain ⟨k1, c1, hc1, hkc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hc00) p hp.ne_one
  obtain ⟨x, N, hxN, hPx, hnot⟩ := hIr (c + k1)
  set y := ((A - 1) ^ 2 : Module.End ℤ G) x with hy
  have hcT : ∀ T : Module.End ℤ G, Commute T Z → ∀ t : ℤ[X], Commute T (Polynomial.aeval Z t) := by
    intro T hT t
    induction t using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial n c => rw [Polynomial.aeval_monomial]; exact (Commute.symm (show Commute (algebraMap ℤ (Module.End ℤ G) c) T from Algebra.commutes c T)).mul_right (hT.pow_right n)
  have hA2 : Commute ((A - 1) ^ 2 : Module.End ℤ G) Z := (hAZ.sub_left (Commute.one_left Z)).pow_left 2
  have hcomm := hcT _ hA2
  have hPq : Polynomial.aeval Z (Pp.comp q) x = 0 := by rw [Polynomial.aeval_comp]; exact hPx
  have hPy : Polynomial.aeval Z (Pp.comp q) y = 0 := by
    rw [hy, ← Module.End.mul_apply, ← (hcomm (Pp.comp q)).eq, Module.End.mul_apply, hPq, map_zero]
  set x' := Polynomial.aeval Z (C d1 * b1) x with hx'
  have hx'N : p ^ N • x' = 0 := by rw [hx', ← map_nsmul, hxN, map_zero]
  have h1 := hc x' N hx'N
  have hyx : ((A - 1) ^ 2 : Module.End ℤ G) x' = Polynomial.aeval Z (C d1 * b1) y := by
    rw [hx', hy, ← Module.End.mul_apply, (hcomm _).eq, Module.End.mul_apply]
  rw [hyx] at h1
  have hey : Polynomial.aeval Z e (Polynomial.aeval Z (C d1 * b1) y) = c0 • y := by
    have h1 := hop y
    rw [hPy, map_zero, zero_add] at h1
    rw [← h1]
    show (Polynomial.aeval Z e * Polynomial.aeval Z (C d1 * b1)) y = (Polynomial.aeval Z (C d1 * b1) * Polynomial.aeval Z e) y
    rw [← map_mul, ← map_mul, mul_comm]
  rw [hey] at h1
  have h2 : p ^ c • ((c0.natAbs : ℤ) • y) ∈ Nz := by
    rcases Int.natAbs_eq c0 with h | h
    · rw [← h]; exact h1
    · have e : (c0.natAbs : ℤ) = -c0 := by omega
      rw [e, neg_smul, smul_neg]
      exact Nz.neg_mem h1
  set z := p ^ (c + k1) • y with hz
  have hz1 : c1 • z ∈ Nz := by
    have e : c1 • z = p ^ c • ((c0.natAbs : ℤ) • y) := by
      rw [hz, hkc, natCast_zsmul, smul_smul, smul_smul, pow_add]
      congr 1; ring
    rw [e]; exact h2
  have hyN : p ^ N • y = 0 := by rw [hy, ← map_nsmul, hxN, map_zero]
  have hzN : p ^ N • z = 0 := by rw [hz, smul_comm, hyN, smul_zero]
  apply hnot
  show z ∈ Nz
  have hcop1 : Nat.Coprime c1 (p ^ N) :=
    Nat.Coprime.pow_right N (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hc1))
  have hg := Nat.gcd_eq_gcd_ab c1 (p ^ N)
  rw [hcop1, Nat.cast_one] at hg
  have hdz : (Nat.gcdA c1 (p ^ N)) • (c1 • z) + (Nat.gcdB c1 (p ^ N)) • (p ^ N • z) = z := by
    rw [← natCast_zsmul z c1, ← natCast_zsmul z (p ^ N), smul_smul, smul_smul, ← add_smul]
    rw [show Nat.gcdA c1 (p ^ N) * (c1 : ℤ) + Nat.gcdB c1 (p ^ N) * ((p ^ N : ℕ) : ℤ) = 1 by rw [hg]; ring, one_smul]
  rw [← hdz, hzN, smul_zero, add_zero]
  exact Nz.zsmul_mem hz1 _
end PadicSections.G.LocalCurveModels
