import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.NearPointDifferences
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.ResidueFieldMap
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
section U5Ud
variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_norm_sum_le {ι : Type} (F : Finset ι) (f : ι → ℂ_[l]) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ F, ‖f i‖ ≤ t) : ‖∑ i ∈ F, f i‖ ≤ t :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ht h

theorem lipschitz_norm_pow_sub_pow_le_norm_sub₆ {a b : ℂ_[l]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖ ≤ 1 :=
    padicComplex_norm_sum_le _ _ zero_le_one (fun i _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity) (pow_le_one₀ (norm_nonneg _) hb))
  calc ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖ * ‖a - b‖ ≤ 1 * ‖a - b‖ := by gcongr
    _ = ‖a - b‖ := one_mul _

theorem norm_prime_padicComplex_eq_inv : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have e : ‖(l : ℂ_[l])‖ = ‖(l : ℚ_[l])‖ := by rw [← PadicComplex.norm_extends']; congr 1; simp
  rw [e, Padic.norm_p]

theorem norm_natCast_le_inv_of_dvd₂ {n : ℕ} (h : l ∣ n) : ‖(n : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul, norm_prime_padicComplex_eq_inv]
  have : ‖(t : ℂ_[l])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[l] t
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  nlinarith

theorem norm_add_pow_prime_sub_le₃ {a b : ℂ_[l]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖(a + b) ^ l - a ^ l - b ^ l‖ ≤ (l : ℝ)⁻¹ := by
  have hp := (Fact.out : l.Prime)
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [add_pow, Finset.sum_range_succ, show Finset.range l = Finset.range (k + 1) by rw [hk], Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero, Nat.cast_one, mul_one, one_mul]
  rw [show ∀ u v w : ℂ_[l], u + v + w - w - v = u by intros; ring]
  refine padicComplex_norm_sum_le _ _ h0 (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hi' : i + 1 < l := by omega
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hc := norm_natCast_le_inv_of_dvd₂ (hp.dvd_choose_self (Nat.succ_ne_zero i) hi')
  have h1 : ‖a‖ ^ (i + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
  have h2 : ‖b‖ ^ (l - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  calc ‖a‖ ^ (i + 1) * ‖b‖ ^ (l - (i + 1)) * ‖((l.choose (i + 1) : ℕ) : ℂ_[l])‖ ≤ 1 * 1 * (l : ℝ)⁻¹ := by gcongr
    _ = (l : ℝ)⁻¹ := by ring

theorem norm_add_pow_prime_pow_sub_le₃ {a b : ℂ_[l]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖(a + b) ^ l ^ m - a ^ l ^ m - b ^ l ^ m‖ ≤ (l : ℝ)⁻¹ := by
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  induction m with
  | zero => simp [h0]
  | succ k ih =>
    set A := a ^ l ^ k
    set B := b ^ l ^ k
    have hA : ‖A‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    have hB : ‖B‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
    have hab : ‖a + b‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
    have hC : ‖(a + b) ^ l ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hab
    have hAB : ‖A + B‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA hB)
    have e1 : (a + b) ^ l ^ (k + 1) - a ^ l ^ (k + 1) - b ^ l ^ (k + 1) =
        (((a + b) ^ l ^ k) ^ l - (A + B) ^ l) + ((A + B) ^ l - A ^ l - B ^ l) := by
      simp only [A, B, pow_succ, pow_mul]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (norm_add_pow_prime_sub_le₃ hA hB))
    exact (lipschitz_norm_pow_sub_pow_le_norm_sub₆ hC hAB l).trans (by rw [show (a + b) ^ l ^ k - (A + B) = (a + b) ^ l ^ k - A - B by ring]; exact ih)

def RingHomPrimePowerMap (φ : ℂ_[l] →+* ℂ_[l]) (m : ℕ) (c : ℂ_[l]) : ℂ_[l] := φ c ^ l ^ m

theorem nh_frobeniusTwistMap (φ : ℂ_[l] →+* ℂ_[l]) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (m : ℕ) {ρ : ℝ} (hρ : (l : ℝ)⁻¹ ≤ ρ) :
    IsApproximateHom (RingHomPrimePowerMap φ m) ρ := by
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  have hq : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  refine ⟨by simp [RingHomPrimePowerMap]; exact h0.trans hρ, fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · rw [RingHomPrimePowerMap, norm_pow, hφ]
    exact le_max_of_le_left (pow_le_of_le_one (norm_nonneg _) hx hq)
  · rw [RingHomPrimePowerMap, RingHomPrimePowerMap, RingHomPrimePowerMap, map_add]
    exact (norm_add_pow_prime_pow_sub_le₃ (by rw [hφ]; exact hx) (by rw [hφ]; exact hy) m).trans hρ
  · rw [RingHomPrimePowerMap, RingHomPrimePowerMap, RingHomPrimePowerMap, map_mul, mul_pow, sub_self, norm_zero]; exact h0.trans hρ

theorem isNormContracting_frobeniusTwistMap (φ : ℂ_[l] →+* ℂ_[l]) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (m : ℕ) : IsNormContracting (RingHomPrimePowerMap φ m) := by
  have hq : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  refine ⟨by simp only [RingHomPrimePowerMap, map_zero]; exact zero_pow hq, fun z hz => ?_, fun z hz => ?_, fun z w h => ?_⟩
  · rw [RingHomPrimePowerMap, norm_pow, hφ]; exact pow_le_of_le_one (norm_nonneg _) hz hq
  · rw [RingHomPrimePowerMap, norm_pow, hφ, hz, one_pow]
  · rw [RingHomPrimePowerMap, RingHomPrimePowerMap, norm_pow, norm_pow, hφ, hφ]; exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem norm_frobeniusTwistMap_sub_le (φ : ℂ_[l] →+* ℂ_[l]) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (m : ℕ) {a b : ℂ_[l]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖RingHomPrimePowerMap φ m a - RingHomPrimePowerMap φ m b‖ ≤ ‖a - b‖ := by
  rw [RingHomPrimePowerMap, RingHomPrimePowerMap]
  refine (lipschitz_norm_pow_sub_pow_le_norm_sub₆ (by rw [hφ]; exact ha) (by rw [hφ]; exact hb) _).trans ?_
  rw [← map_sub, hφ]

end U5Ud
end PadicSections.G.LocalCurveModels
