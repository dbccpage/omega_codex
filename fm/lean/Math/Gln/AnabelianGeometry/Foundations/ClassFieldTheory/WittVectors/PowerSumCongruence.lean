import Mathlib
noncomputable section
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open PowerSeries
variable {R : Type} [CommRing R]
def EsymmSeries (A : Multiset R) : R⟦X⟧ := (A.map fun a => 1 + C a * X).prod
def AltPowerSumSeries (A : Multiset R) : R⟦X⟧ := mk fun m => (-1) ^ m * (A.map (· ^ (m + 1))).sum
theorem coeff_esymmSeries (A : Multiset R) (i : ℕ) : coeff i (EsymmSeries A) = A.esymm i := by
  induction A using Multiset.induction_on generalizing i with
  | empty => cases i <;> simp [EsymmSeries, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons a A ih =>
    have : EsymmSeries (a ::ₘ A) = EsymmSeries A + C a * (EsymmSeries A * X) := by
      simp only [EsymmSeries, Multiset.map_cons, Multiset.prod_cons]; ring
    rw [this, map_add, coeff_C_mul]
    cases i with
    | zero => rw [ih]; simp [Multiset.esymm]
    | succ i =>
      rw [coeff_succ_mul_X, ih, ih]
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]
theorem derivative_esymmSeries (A : Multiset R) : derivative (R := R) (EsymmSeries A) = EsymmSeries A * AltPowerSumSeries A := by
  induction A using Multiset.induction_on with
  | empty => ext i; simp [EsymmSeries, AltPowerSumSeries]
  | cons a A ih =>
    have h1 : EsymmSeries (a ::ₘ A) = (1 + C a * X) * EsymmSeries A := by
      simp only [EsymmSeries, Multiset.map_cons, Multiset.prod_cons]
    have h2 : AltPowerSumSeries (a ::ₘ A) = mk (fun m => (-1) ^ m * a ^ (m + 1)) + AltPowerSumSeries A := by
      ext m; simp [AltPowerSumSeries, mul_add]
    have h3 : (1 + C a * X) * mk (fun m => (-1) ^ m * a ^ (m + 1)) = (C a : R⟦X⟧) := by
      ext m
      rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul]
      cases m with
      | zero => simp
      | succ m => rw [coeff_succ_X_mul]; simp; ring
    have h4 : derivative (R := R) (1 + C a * X : R⟦X⟧) = C a := by
      simp [Derivation.leibniz]
    rw [h1, h2, Derivation.leibniz, ih, h4]
    simp only [smul_eq_mul]
    linear_combination (-EsymmSeries A) * h3
theorem pow_succ_dvd_pow_succ_mul_of_eq {p : ℕ} (hp : p.Prime) (n k : ℕ) (c d : R) (h : ((k + 1 : ℕ) : R) * c = (p : R) ^ n * d) :
    (p : R) ^ (n + 1) ∣ (p : R) ^ (k + 1) * c := by
  obtain ⟨a, m, hm, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero k) p hp.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have ha : a ≤ k := by
    have h1 := Nat.lt_pow_self (n := a) hp.one_lt
    have h2 : p ^ a ≤ p ^ a * m := Nat.le_mul_of_pos_right _ hm0
    omega
  have hc : IsCoprime ((p : R) ^ (n + 1)) (m : R) := by
    have := (Nat.Coprime.pow_left (n + 1) ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)).isCoprime.map (Int.castRingHom R)
    simpa using this
  refine hc.dvd_of_dvd_mul_left ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.succ_eq_add_one] at hk
  rw [hk] at h
  push_cast at h
  exact ⟨(p : R) ^ b * d, by linear_combination (p : R) ^ (b + 1) * h⟩
theorem key_power_series_derivative_congruence {p : ℕ} (hp : p.Prime) (n M : ℕ) (hM : M + 1 = p ^ n) (V G D : R⟦X⟧)
    (h : derivative (R := R) (1 + (p : R⟦X⟧) * V + X ^ (M + 2) * G) = (1 + (p : R⟦X⟧) * V + X ^ (M + 2) * G) * D) :
    (p : R) ^ (n + 1) ∣ coeff M D := by
  have hp0 : derivative (R := R) (p : R⟦X⟧) = 0 := Derivation.map_natCast _ p
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero, hp0, derivative_X, smul_eq_mul, nsmul_eq_mul] at h
  have hg := geom_sum_mul (-((p : R⟦X⟧) * V)) (n + 1)
  set Γ := ∑ i ∈ Finset.range (n + 1), (-((p : R⟦X⟧) * V)) ^ i with hΓ
  have hD : D = C ((p : R) ^ (n + 1)) * ((-V) ^ (n + 1) * D) + (p : R⟦X⟧) * derivative (R := R) V * Γ
      + X ^ (M + 1) * (Γ * (X * derivative (R := R) G + G * ((M + 2 : ℕ) : R⟦X⟧) - X * G * D)) := by
    have e1 : (-((p : R⟦X⟧) * V)) ^ (n + 1) = C ((p : R) ^ (n + 1)) * (-V) ^ (n + 1) := by
      rw [map_pow, map_natCast, ← mul_pow]; ring
    have e2 : M + 2 - 1 = M + 1 := rfl
    rw [e2] at h
    rw [e1] at hg
    linear_combination D * hg - Γ * h
  rw [hD, map_add, map_add, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), add_zero]
  refine dvd_add (dvd_mul_right _ _) ?_
  rw [hΓ, Finset.mul_sum, map_sum]
  refine Finset.dvd_sum fun k _ => ?_
  have e : (p : R⟦X⟧) * derivative (R := R) V * (-((p : R⟦X⟧) * V)) ^ k = C ((-1) ^ k * (p : R) ^ (k + 1)) * (V ^ k * derivative (R := R) V) := by
    simp only [map_mul, map_pow, map_natCast, map_neg, map_one]; rw [neg_pow]; ring
  rw [e, coeff_C_mul, mul_assoc]
  refine Dvd.dvd.mul_left (pow_succ_dvd_pow_succ_mul_of_eq hp n k _ (coeff (M + 1) (V ^ (k + 1))) ?_) _
  have := congrArg (coeff M) (Derivation.leibniz_pow (derivative (R := R)) V (k + 1))
  rw [coeff_derivative, map_nsmul, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel] at this
  rw [← this, ← Nat.cast_pow, ← hM]; push_cast; ring
theorem pow_dvd_powerSum_sub_of_esymm_congr {p : ℕ} (hp : p.Prime) (n : ℕ) (A B : Multiset R)
    (h : ∀ i ≤ p ^ n, (p : R) ∣ A.esymm i - B.esymm i) :
    (p : R) ^ (n + 1) ∣ (A.map (· ^ p ^ n)).sum - (B.map (· ^ p ^ n)).sum := by
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = p ^ n := ⟨p ^ n - 1, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)⟩
  choose! e he using h
  have hX : X ^ (M + 2) ∣ EsymmSeries A - EsymmSeries B - (p : R⟦X⟧) * mk e := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sub, coeff_esymmSeries, coeff_esymmSeries, he m (by omega), ← map_natCast (C (R := R)), coeff_C_mul]
    simp
  obtain ⟨G, hG⟩ := hX
  have hQ : EsymmSeries B * invOfUnit (EsymmSeries B) 1 = 1 := mul_invOfUnit _ _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_esymmSeries]; simp [Multiset.esymm])
  set Q := invOfUnit (EsymmSeries B) 1
  set U := 1 + (p : R⟦X⟧) * (mk e * Q) + X ^ (M + 2) * (G * Q) with hU
  have hP : EsymmSeries A = EsymmSeries B * U := by
    rw [hU]; linear_combination hG - ((p : R⟦X⟧) * mk e + X ^ (M + 2) * G) * hQ
  have hd := derivative_esymmSeries A
  rw [hP, Derivation.leibniz, derivative_esymmSeries B] at hd
  simp only [smul_eq_mul] at hd
  have := key_power_series_derivative_congruence hp n M hM (mk e * Q) (G * Q) (AltPowerSumSeries A - AltPowerSumSeries B) (by
    rw [← hU]; linear_combination Q * hd - (derivative (R := R) U - U * (AltPowerSumSeries A - AltPowerSumSeries B)) * hQ)
  simp only [AltPowerSumSeries, map_sub, coeff_mk, hM, ← mul_sub] at this
  exact (((isUnit_one.neg).pow M).dvd_mul_left).1 this

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
