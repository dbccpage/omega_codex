import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.AffineMaps
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem padicInt_natCast_prime_ne_zero₂ : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem allCoordsDvdPow_vecMul_pow_sub {A : Matrix (Fin h) (Fin h) ℤ_[p]} (hA : IsOneModPrime A) {s : ℕ} {e : Fin h → ℤ_[p]}
    (he : AllCoordsDvdPow s e) (i : ℕ) : AllCoordsDvdPow (s + 2) (e ᵥ* A ^ i - e - (i : ℤ_[p]) • (e ᵥ* A - e)) := by
  induction i with
  | zero => simp only [pow_zero, Matrix.vecMul_one, sub_self, Nat.cast_zero, zero_smul]; exact pPowDvd_zero _
  | succ i ih =>
    have hu : AllCoordsDvdPow (s + 1) (e ᵥ* A ^ i - e) := congrOneModP_pow hA i s e he
    have e1 : e ᵥ* A ^ (i + 1) - e - ((i + 1 : ℕ) : ℤ_[p]) • (e ᵥ* A - e) =
        (e ᵥ* A ^ i - e - (i : ℤ_[p]) • (e ᵥ* A - e)) + ((e ᵥ* A ^ i - e) ᵥ* A - (e ᵥ* A ^ i - e)) := by
      rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, ← pow_succ, Nat.cast_succ, add_smul, one_smul]
      abel
    rw [e1]
    exact pPowDvd_add ih (hA (s + 1) _ hu)

theorem sum_range_prime_natCast (hp2 : p ≠ 2) : ∑ i ∈ Finset.range p, (i : ℤ_[p]) = (p : ℤ_[p]) * ((p - 1) / 2 : ℕ) := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  have e1 := Finset.sum_range_id_mul_two p
  have e2 : ∑ i ∈ Finset.range p, i = p * ((p - 1) / 2) := by
    have e3 : (p - 1) / 2 = k := by omega
    rw [e3]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
    rw [e1, hk]
    simp only [add_tsub_cancel_right]
    ring
  rw [← Nat.cast_sum, e2, Nat.cast_mul]

theorem allCoordsDvdPow_sum_vecMul_pow_sub (hp2 : p ≠ 2) {A : Matrix (Fin h) (Fin h) ℤ_[p]} (hA : IsOneModPrime A) {s : ℕ} {e : Fin h → ℤ_[p]}
    (he : AllCoordsDvdPow s e) : AllCoordsDvdPow (s + 2) (∑ i ∈ Finset.range p, e ᵥ* A ^ i - (p : ℤ_[p]) • e) := by
  have e1 : ∑ i ∈ Finset.range p, e ᵥ* A ^ i - (p : ℤ_[p]) • e =
      ∑ i ∈ Finset.range p, (e ᵥ* A ^ i - e - (i : ℤ_[p]) • (e ᵥ* A - e)) +
        (∑ i ∈ Finset.range p, (i : ℤ_[p])) • (e ᵥ* A - e) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_smul, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    abel
  rw [e1, sum_range_prime_natCast hp2, mul_smul]
  exact pPowDvd_add (pPowDvd_sum _ _ fun i _ => allCoordsDvdPow_vecMul_pow_sub hA he i)
    (pPowDvd_succ_p_smul (pPowDvd_smul _ (hA s e he)))

theorem hasExactValuation_iterate_prime (hp2 : p ≠ 2) {T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]} {A : Matrix (Fin h) (Fin h) ℤ_[p]}
    (hT : IsAffineWithLinearPart T A) (hA : IsOneModPrime A) {v : ℕ} {y : Fin h → ℤ_[p]} (hv : HasExactValuation v (T y - y)) :
    HasExactValuation (v + 1) (T^[p] y - y) := by
  rw [affine_iterate_sub_eq_sum hT]
  set d := T y - y
  have hr := allCoordsDvdPow_sum_vecMul_pow_sub hp2 hA hv.1
  set r := ∑ i ∈ Finset.range p, d ᵥ* A ^ i - (p : ℤ_[p]) • d
  have e1 : ∑ i ∈ Finset.range p, d ᵥ* A ^ i = (p : ℤ_[p]) • d + r := by
    simp only [r]; abel
  rw [e1]
  refine ⟨pPowDvd_add (pPowDvd_succ_p_smul hv.1) (pPowDvd_of_le (by omega) hr), fun hc => hv.2 fun i => ?_⟩
  have e2 : (p : ℤ_[p]) • d = ((p : ℤ_[p]) • d + r) - r := by abel
  have h3 := pPowDvd_sub hc hr (i := i)
  rw [← e2] at h3
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  rw [show v + 1 + 1 = (v + 1) + 1 from rfl, pow_succ'] at h3
  exact (mul_dvd_mul_iff_left padicInt_natCast_prime_ne_zero₂).1 h3

theorem hasExactValuation_iterate_prime_pow (hp2 : p ≠ 2) {T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]} {A : Matrix (Fin h) (Fin h) ℤ_[p]}
    (hT : IsAffineWithLinearPart T A) (hA : IsOneModPrime A) {v : ℕ} {y : Fin h → ℤ_[p]} (hv : HasExactValuation v (T y - y)) (j : ℕ) :
    HasExactValuation (v + j) (T^[p ^ j] y - y) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ, Function.iterate_mul, ← add_assoc]
    exact hasExactValuation_iterate_prime hp2 (affine_iterate hT _) (congrOneModP_pow hA _) ih

theorem hasExactValuation_add {v : ℕ} {d r : Fin h → ℤ_[p]} (hv : HasExactValuation v d) (hr : AllCoordsDvdPow (v + 1) r) : HasExactValuation v (d + r) :=
  ⟨pPowDvd_add hv.1 (pPowDvd_of_le (by omega) hr), fun hc => hv.2 (by simpa using pPowDvd_sub hc hr)⟩

theorem exists_hasExactValuation_lt {M : ℕ} {e : Fin h → ℤ_[p]} (he : ¬ AllCoordsDvdPow M e) : ∃ v < M, HasExactValuation v e := by
  classical
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · exact absurd (fun i => by rw [h0, pow_zero]; exact one_dvd _) he
    · exact h0
  have hex : ∃ v, ¬ AllCoordsDvdPow (v + 1) e := ⟨M - 1, by rwa [Nat.sub_add_cancel hM]⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (show ¬ AllCoordsDvdPow (M - 1 + 1) e by rwa [Nat.sub_add_cancel hM])
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; intro i; rw [pow_zero]; exact one_dvd _
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [not_not, Nat.sub_add_cancel h0] at this
      exact this

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
