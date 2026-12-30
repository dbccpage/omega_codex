import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.StationaryPhase.OneVariable

namespace AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
noncomputable section
open Finset
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
variable {e : ℚ_[p] → ℂ_[p]} {lg : ℤ_[p] → ℤ_[p]}

theorem sum_range_mul_eq_sum_sum₂ {β : Type} [AddCommMonoid β] (f : ℕ → β) (A B : ℕ) :
    ∑ k ∈ range (A * B), f k = ∑ i ∈ range A, ∑ j ∈ range B, f (i + A * j) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ (fun j => f (_ + A * j))]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

theorem geom_sum_rootOfUnity_eq_ite {ζ : ℂ_[p]} {m : ℕ} (hm : ζ ^ m = 1) :
    ∑ z ∈ range m, ζ ^ z = if ζ = 1 then (m : ℂ_[p]) else 0 := by
  split_ifs with h
  · simp [h]
  · have := geom_sum_mul ζ m
    rw [hm, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h)

theorem phaseFourierSummand_add_mul (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {N M l : ℕ} (hN : 2 ≤ N)
    (hNl : N ≤ l) (hl : 2 ≤ l) (hM : M ≤ 2 * l - 2) (α : ℤ_[p]) (n d y₀ z : ℕ) :
    phaseFourierSummand e lg N M α n d (y₀ + p ^ l * z) =
      phaseFourierSummand e lg N M α n d y₀ * phaseSummandRatio e lg M α n l d y₀ ^ z := by
  have ecast : (((y₀ + p ^ l * z : ℕ)) : ℤ_[p]) = (y₀ : ℤ_[p]) + (p : ℤ_[p]) ^ l * (z : ℤ_[p]) := by
    push_cast; ring
  have epart : e (-((d : ℚ_[p]) * (((y₀ + p ^ l * z : ℕ)) : ℚ_[p])) / (p : ℚ_[p]) ^ n) =
      e (-((d : ℚ_[p]) * (y₀ : ℚ_[p])) / (p : ℚ_[p]) ^ n) *
        e (-((d : ℚ_[p]) * (p : ℚ_[p]) ^ l) / (p : ℚ_[p]) ^ n) ^ z := by
    rw [← addCharIntegerKernel_natCast_mul he, ← addCharIntegerKernel_add he]; congr 1; push_cast; ring
  have hpz : ‖(p : ℤ_[p]) ^ l * (z : ℤ_[p])‖ ≤ InvPrimePow₂ p N :=
    (norm_ppow_mul l _).trans (Pn_antitone_of_le hNl)
  unfold phaseFourierSummand phaseSummandRatio
  rw [epart]
  by_cases hy : ‖(y₀ : ℤ_[p]) - 1‖ ≤ InvPrimePow₂ p N
  · obtain ⟨hc, -⟩ := mul_inv_eq_one_and_norm_inv_eq_one hN hy
    set c := (y₀ : ℤ_[p]).inv
    have hy' : ‖(((y₀ + p ^ l * z : ℕ)) : ℤ_[p]) - 1‖ ≤ InvPrimePow₂ p N := by
      rw [ecast, show (y₀ : ℤ_[p]) + (p : ℤ_[p]) ^ l * z - 1 =
        ((y₀ : ℤ_[p]) - 1) + (p : ℤ_[p]) ^ l * z by ring]
      exact (padicInt_norm_add_le_max _ _).trans (max_le hy hpz)
    have key : (y₀ : ℤ_[p]) + (p : ℤ_[p]) ^ l * (z : ℤ_[p]) =
        (y₀ : ℤ_[p]) * (1 + (p : ℤ_[p]) ^ l * c * (z : ℤ_[p])) := by
      linear_combination (-((p : ℤ_[p]) ^ l * (z : ℤ_[p]))) * hc
    have m1 : (y₀ : ℤ_[p]) ∈ U2 p := mem_principalUnits_of_norm_sub_one_le hN hy
    have hA : ‖(p : ℤ_[p]) ^ l * c * (z : ℤ_[p])‖ ≤ InvPrimePow₂ p l := by
      rw [mul_assoc]; exact norm_ppow_mul l _
    have m2 := one_add_mem_U2 hl hA
    have hh : logPhaseIndicator e lg N M α (((y₀ + p ^ l * z : ℕ)) : ℤ_[p]) =
        logPhaseIndicator e lg N M α (y₀ : ℤ_[p]) * localLogPhaseChar e lg M l α c (z : ℤ_[p]) := by
      unfold logPhaseIndicator localLogPhaseChar
      rw [if_pos hy', if_pos hy, addChar_div_pow_mul he, ecast, key, hmul _ m1 _ m2, mul_add]
    rw [hh, localLogPhaseChar_natCast he hmul hnorm hl hM, mul_pow]
    ring
  · have hy' : ¬ ‖(((y₀ + p ^ l * z : ℕ)) : ℤ_[p]) - 1‖ ≤ InvPrimePow₂ p N := by
      intro h
      apply hy
      rw [ecast] at h
      rw [show (y₀ : ℤ_[p]) - 1 = ((y₀ : ℤ_[p]) + (p : ℤ_[p]) ^ l * z - 1) +
        (-((p : ℤ_[p]) ^ l * z)) by ring]
      exact (padicInt_norm_add_le_max _ _).trans (max_le h (by rw [norm_neg]; exact hpz))
    unfold logPhaseIndicator
    rw [if_neg hy', if_neg hy]
    simp

theorem phaseSummandRatio_pow_eq_one (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {M l r : ℕ} (hl : 2 ≤ l)
    (hM : M ≤ 2 * l - 2) (hr : M + 2 ≤ l + r) (α : ℤ_[p]) (d y₀ : ℕ) :
    phaseSummandRatio e lg M α (l + r) l d y₀ ^ (p ^ r) = 1 := by
  unfold phaseSummandRatio
  rw [mul_pow, ← localLogPhaseChar_natCast he hmul hnorm hl hM, Nat.cast_pow, localLogPhaseChar_prime_pow_eq_one he hnorm hr,
    one_mul, ← addCharIntegerKernel_natCast_mul he]
  apply addChar_eq_one_of_norm_le_one he
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  convert_to ‖-(d : ℚ_[p])‖ ≤ 1 using 2
  · push_cast
    rw [pow_add]
    field_simp
  · rw [norm_neg]; exact norm_natCast_Q d

theorem sum_phaseFourierSummand_eq (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {N M l r : ℕ} (hN : 2 ≤ N)
    (hNl : N ≤ l) (hl : 2 ≤ l) (hM : M ≤ 2 * l - 2) (hr : M + 2 ≤ l + r) (α : ℤ_[p]) (d : ℕ) :
    ∑ k ∈ range (p ^ (l + r)), phaseFourierSummand e lg N M α (l + r) d k =
      ∑ y₀ ∈ range (p ^ l), phaseFourierSummand e lg N M α (l + r) d y₀ *
        (if phaseSummandRatio e lg M α (l + r) l d y₀ = 1 then ((p ^ r : ℕ) : ℂ_[p]) else 0) := by
  rw [pow_add, sum_range_mul_eq_sum_sum₂]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  simp_rw [phaseFourierSummand_add_mul he hmul hnorm hN hNl hl hM]
  rw [← Finset.mul_sum, geom_sum_rootOfUnity_eq_ite (phaseSummandRatio_pow_eq_one he hmul hnorm hl hM hr α d y₀)]

theorem norm_sum_phaseFourierSummand_le (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {N M l r : ℕ} (hN : 2 ≤ N)
    (hNl : N ≤ l) (hl : 2 ≤ l) (hM : M ≤ 2 * l - 2) (hr : M + 2 ≤ l + r) (α : ℤ_[p]) (d : ℕ) :
    ‖((p : ℂ_[p]) ^ (l + r))⁻¹ * ∑ k ∈ range (p ^ (l + r)), phaseFourierSummand e lg N M α (l + r) d k‖ ≤
      (p : ℝ) ^ l := by
  rw [sum_phaseFourierSummand_eq he hmul hnorm hN hNl hl hM hr, norm_mul, norm_inv, norm_pow, padicComplex_norm_p]
  have hp0 : (p : ℝ) ≠ 0 := prime_real_pos.ne'
  have hb : ‖∑ y₀ ∈ range (p ^ l), phaseFourierSummand e lg N M α (l + r) d y₀ *
      (if phaseSummandRatio e lg M α (l + r) l d y₀ = 1 then ((p ^ r : ℕ) : ℂ_[p]) else 0)‖ ≤
      ((p : ℝ)⁻¹) ^ r := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y₀ _ => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_phaseFourierSummand_le_one he _ _ _ _ _ _)).trans ?_
    split_ifs
    · rw [Nat.cast_pow, norm_pow, padicComplex_norm_p]
    · rw [norm_zero]; positivity
  calc (((p : ℝ)⁻¹) ^ (l + r))⁻¹ * _ ≤ (((p : ℝ)⁻¹) ^ (l + r))⁻¹ * ((p : ℝ)⁻¹) ^ r :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (p : ℝ) ^ l := by
        simp only [inv_pow, inv_inv]
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), mul_one]

theorem sum_phaseFourierSummand_eq_zero (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {N M l r a k₀ : ℕ} (hN : 2 ≤ N)
    (hNl : N ≤ l) (hl : 2 ≤ l) (hM : M ≤ 2 * l - 2) (hr : l + r = M + 2)
    (hk₀ : l + k₀ + a = M + 1) {α : ℤ_[p]} (hα : ‖α‖ = InvPrimePow₂ p a) {d : ℕ} (hd : p ^ (a + 1) ∣ d) :
    ∑ k ∈ range (p ^ (l + r)), phaseFourierSummand e lg N M α (l + r) d k = 0 := by
  rw [sum_phaseFourierSummand_eq he hmul hnorm hN hNl hl hM hr.ge]
  refine Finset.sum_eq_zero fun y₀ _ => ?_
  by_cases hy : ‖(y₀ : ℤ_[p]) - 1‖ ≤ InvPrimePow₂ p N
  · obtain ⟨-, hc⟩ := mul_inv_eq_one_and_norm_inv_eq_one hN hy
    have hE : e (-((d : ℚ_[p]) * (p : ℚ_[p]) ^ l) / (p : ℚ_[p]) ^ (l + r)) ^ (p ^ k₀) = 1 := by
      rw [← addCharIntegerKernel_natCast_mul he]
      apply addChar_eq_one_of_norm_le_one he
      obtain ⟨d', rfl⟩ := hd
      have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      convert_to ‖-(d' : ℚ_[p])‖ ≤ 1 using 2
      · push_cast
        rw [show l + r = (a + 1) + k₀ + l by omega, pow_add, pow_add]
        field_simp
        ring
      · rw [norm_neg]; exact norm_natCast_Q d'
    rw [if_neg, mul_zero]
    intro hz
    have h1 := congrArg (· ^ (p ^ k₀)) hz
    simp only [one_pow] at h1
    unfold phaseSummandRatio at h1
    rw [mul_pow, hE, mul_one, ← localLogPhaseChar_natCast he hmul hnorm hl hM, Nat.cast_pow] at h1
    exact localLogPhaseChar_prime_pow_ne_one he hnorm hl hk₀ hα hc h1
  · have h0 : phaseFourierSummand e lg N M α (l + r) d y₀ = 0 := by
      unfold phaseFourierSummand logPhaseIndicator; rw [if_neg hy, zero_mul]
    rw [h0, zero_mul]

end
end AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
