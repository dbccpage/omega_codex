import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.WittAdicCompleteness

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ)

def cyclotomicWittPowerBasis : Module.Basis (Fin (cyclotomic (p ^ (k + 1)) (wittTiltIntegers p)).natDegree) (wittTiltIntegers p) (cyclotomicWittRing p k) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic (p ^ (k + 1)) (wittTiltIntegers p))).basis

variable {p k}

theorem smul_eq_cyclotomicWittOf_mul (c : wittTiltIntegers p) (a : cyclotomicWittRing p k) : c • a = cyclotomicWittOf p k c * a := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]; rfl

theorem wittExtension_map_natCast (n : ℕ) : cyclotomicWittOf p k (n : wittTiltIntegers p) = (n : cyclotomicWittRing p k) := map_natCast _ _

theorem exists_prime_eq_pi_mul : ∃ u : cyclotomicWittRing p k, (p : cyclotomicWittRing p k) = cyclotomicWittRootSubOne p k * u := by
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (p := cyclotomic (p ^ (k + 1)) (wittTiltIntegers p)) (a := 1)
  have h := congrArg (AdjoinRoot.mk (cyclotomic (p ^ (k + 1)) (wittTiltIntegers p))) hg
  rw [eval_one_cyclotomic_prime_pow k, map_sub, map_mul, map_sub, AdjoinRoot.mk_self,
    AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_natCast, map_one] at h
  refine ⟨-AdjoinRoot.mk _ g, ?_⟩
  rw [cyclotomicWittRootSubOne, cyclotomicWittRoot]
  linear_combination -h

theorem exists_pi_pow_eq_prime_mul : ∃ (e : ℕ) (v : cyclotomicWittRing p k), 0 < e ∧ cyclotomicWittRootSubOne p k ^ e = (p : cyclotomicWittRing p k) * v := by
  have he : 0 < p ^ (k + 1) - p ^ k :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self k))
  have h1 := cyclotomic_mul_prime_pow_eq (ZMod p) (m := 1) hp.out.not_dvd_one (Nat.succ_pos k)
  simp only [mul_one, cyclotomic_one, Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1
  have h2 : C (p : ℤ) ∣ cyclotomic (p ^ (k + 1)) ℤ - (X - 1) ^ (p ^ (k + 1) - p ^ k) := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)), ← coeff_map,
      Polynomial.map_sub, map_cyclotomic, h1, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one, sub_self, coeff_zero]
  obtain ⟨g, hg⟩ := h2
  have h3 := congrArg (aeval (cyclotomicWittRoot p k)) hg
  have h0 : aeval (cyclotomicWittRoot p k) (cyclotomic (p ^ (k + 1)) ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact eval_cyclotomic_cyclotomicWittRoot p k
  rw [map_sub, h0, map_pow, map_sub, aeval_X, map_one, map_mul, aeval_C, eq_intCast,
    Int.cast_natCast] at h3
  refine ⟨_, -aeval (cyclotomicWittRoot p k) g, he, ?_⟩
  rw [cyclotomicWittRootSubOne]
  linear_combination -h3

theorem exists_eq_cyclotomicWittOf_add_rootSubOne_mul (a : cyclotomicWittRing p k) : ∃ (w : wittTiltIntegers p) (b : cyclotomicWittRing p k), a = cyclotomicWittOf p k w + cyclotomicWittRootSubOne p k * b := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := 1)
  refine ⟨f.eval 1, AdjoinRoot.mk _ g, ?_⟩
  have h := congrArg (AdjoinRoot.mk (cyclotomic (p ^ (k + 1)) (wittTiltIntegers p))) hg
  rw [map_sub, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_one] at h
  rw [cyclotomicWittRootSubOne, cyclotomicWittRoot, cyclotomicWittOf]
  linear_combination h

theorem cyclotomicWittReduction_of_eq_coeff_zero (w : wittTiltIntegers p) : cyclotomicWittReduction p k (cyclotomicWittOf p k w) = w.coeff 0 := by
  unfold cyclotomicWittReduction cyclotomicWittLift cyclotomicWittOf
  rw [AdjoinRoot.lift_of]; rfl

theorem cyclotomicWittReduction_rootSubOne : cyclotomicWittReduction p k (cyclotomicWittRootSubOne p k) = 0 := by
  unfold cyclotomicWittRootSubOne cyclotomicWittReduction cyclotomicWittLift cyclotomicWittRoot
  rw [map_sub, AdjoinRoot.lift_root, map_one, sub_self]

theorem prime_pow_smul_cyclotomicWitt (n : ℕ) (y : cyclotomicWittRing p k) : (p : wittTiltIntegers p) ^ n • y = (p : cyclotomicWittRing p k) ^ n * y := by
  rw [smul_eq_cyclotomicWittOf_mul, map_pow, wittExtension_map_natCast]

theorem partial_sum_eq_add_pi_pow_mul (f : ℕ → cyclotomicWittRing p k) (N M : ℕ) (h : N ≤ M) : ∃ r : cyclotomicWittRing p k,
    ∑ i ∈ Finset.range M, cyclotomicWittRootSubOne p k ^ i * f i =
      ∑ i ∈ Finset.range N, cyclotomicWittRootSubOne p k ^ i * f i + cyclotomicWittRootSubOne p k ^ N * r := by
  induction M, h using Nat.le_induction with
  | base => exact ⟨0, by ring⟩
  | succ M hNM ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
    refine ⟨r + cyclotomicWittRootSubOne p k ^ d * f (N + d), ?_⟩
    rw [Finset.sum_range_succ, hr, pow_add (cyclotomicWittRootSubOne p k) N d]
    ring

theorem cyclotomicWittAdicComplete_holds : cyclotomicWittAdicComplete p k := by
  obtain ⟨u, hu⟩ := exists_prime_eq_pi_mul (p := p) (k := k)
  obtain ⟨e, v, he, hv⟩ := exists_pi_pow_eq_prime_mul (p := p) (k := k)
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun f => ?_⟩
  · obtain ⟨w, b, rfl⟩ := exists_eq_cyclotomicWittOf_add_rootSubOne_mul a
    rw [map_add, map_mul, cyclotomicWittReduction_rootSubOne, zero_mul, add_zero, cyclotomicWittReduction_of_eq_coeff_zero] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp
      ((WittVector.mem_span_p_iff_coeff_zero_eq_zero w).mpr ha)
    exact ⟨u * cyclotomicWittOf p k c + b, by rw [map_mul, wittExtension_map_natCast, hu]; ring⟩
  · refine wittTilt_free_eq_zero_of_prime_smul_eq_zero (cyclotomicWittPowerBasis p k) a ?_
    rw [smul_eq_cyclotomicWittOf_mul, wittExtension_map_natCast, hu, mul_assoc, mul_comm u, ← mul_assoc, ha, zero_mul]
  · refine wittTilt_free_eq_zero_of_forall_prime_pow_smul (cyclotomicWittPowerBasis p k) a (fun n => ?_)
    obtain ⟨b, hb⟩ := ha (e * n)
    exact ⟨v ^ n * b, by rw [prime_pow_smul_cyclotomicWitt, hb, pow_mul, hv]; ring⟩
  · let S : ℕ → cyclotomicWittRing p k := fun N => ∑ i ∈ Finset.range N, cyclotomicWittRootSubOne p k ^ i * f i
    obtain ⟨L, hL⟩ := wittTilt_free_exists_padic_limit (cyclotomicWittPowerBasis p k) (fun n => S (e * n)) (fun n => by
      obtain ⟨r, hr⟩ := partial_sum_eq_add_pi_pow_mul f (e * n) (e * (n + 1)) (Nat.mul_le_mul_left e (Nat.le_succ n))
      exact ⟨v ^ n * r, by
        show S (e * (n + 1)) - S (e * n) = _
        rw [prime_pow_smul_cyclotomicWitt]; simp only [S]; rw [hr, pow_mul, hv]; ring⟩)
    refine ⟨L, fun N => ?_⟩
    obtain ⟨r, hr⟩ := partial_sum_eq_add_pi_pow_mul f N (e * N) (Nat.le_mul_of_pos_left N he)
    obtain ⟨y, hy⟩ := hL N
    refine ⟨r + u ^ N * y, ?_⟩
    rw [prime_pow_smul_cyclotomicWitt, hu] at hy
    have hy' : L = S (e * N) + (cyclotomicWittRootSubOne p k * u) ^ N * y := by rw [← hy]; ring
    rw [hy']; simp only [S]; rw [hr]; ring

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
