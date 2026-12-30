import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.ExponentialEstimates

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]

theorem norm_one_add_pow_prime_sub_one_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {u : Cp} {ρ : ℝ} (hu : ‖u‖ ≤ ρ)
    (hρ : ρ ≤ 1) : ‖(1 + u) ^ p - 1‖ ≤ max (ρ * (p : ℝ)⁻¹) (ρ ^ p) := by
  have hp : p.Prime := Fact.out
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hu
  have hexp : (1 + u) ^ p - 1 = ∑ k ∈ range p, u ^ (k + 1) * (p.choose (k + 1) : Cp) := by
    rw [add_comm, add_pow, sum_range_succ']
    simp
  rw [hexp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_left (mul_nonneg hρ0 (inv_nonneg.2 (by positivity)))) fun k hk => ?_
  rw [mem_range] at hk
  rw [norm_mul, norm_pow]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hlt | heq
  · refine le_max_of_le_left ?_
    obtain ⟨m, hm⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) hlt
    have hc : ‖(p.choose (k + 1) : Cp)‖ ≤ (p : ℝ)⁻¹ := by
      rw [hm, Nat.cast_mul, norm_mul, hpC]
      exact mul_le_of_le_one_right (inv_nonneg.2 (by positivity))
        (IsUltrametricDist.norm_natCast_le_one Cp m)
    refine mul_le_mul ?_ hc (norm_nonneg _) hρ0
    exact (pow_le_pow_left₀ (norm_nonneg _) hu _).trans (pow_le_of_le_one hρ0 hρ (by omega))
  · refine le_max_of_le_right ?_
    have hk1 : k + 1 = p := heq
    rw [hk1, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hu _

theorem norm_pow_prime_pow_sub_one_le₂ (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (k : ℕ) :
    ∀ y : Cp, ‖y - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) → ‖y ^ (p ^ k) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hp1 := one_lt_prime_cast_real₅ (p := p)
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp1
  induction k with
  | zero =>
    intro y hy
    simpa [Real.rpow_neg_one] using hy
  | succ k ih =>
    intro y hy
    set ρ := (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (k + 1)) with hρ
    have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
    have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_pos hp0 _).le)
    have hA := norm_one_add_pow_prime_sub_one_le hpC (u := y - 1) hy hρ1
    rw [add_sub_cancel] at hA
    have hρp : ρ ^ p = (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) := by
      rw [hρ, ← Real.rpow_mul_natCast hp0.le]
      congr 1
      rw [pow_succ]
      field_simp
    have hq : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) := by
      rw [← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
      rw [neg_div, neg_le_neg_iff, div_le_one hpk]
      exact one_le_pow₀ hp1.le
    have hstep : ‖y ^ p - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) := by
      refine hA.trans (max_le ?_ (le_of_eq hρp))
      exact (mul_le_of_le_one_left (inv_nonneg.2 hp0.le) hρ1).trans hq
    have := ih (y ^ p) hstep
    rwa [← pow_mul, ← pow_succ'] at this

theorem pow_pk2 (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (k : ℕ) {y : Cp}
    (hy : ‖y - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) :
    ‖y ^ (p ^ (k + 2)) - 1‖ ≤ invPrimeCubeRadius p := by
  have h2 : (2 : ℕ) ≤ p := (Fact.out : p.Prime).two_le
  have hq0 := inv_prime_cast_real_pos (p := p)
  have hq1 := inv_prime_cast_real_lt_one (p := p)
  have h1 := norm_pow_prime_pow_sub_one_le₂ hpC k y hy
  set z := y ^ (p ^ k) with hz
  have hz1 : ‖z ^ p - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    have h := norm_one_add_pow_prime_sub_one_le hpC (u := z - 1) h1 hq1.le
    rw [add_sub_cancel] at h
    refine h.trans (max_le (le_of_eq (by ring)) (pow_le_pow_of_le_one hq0.le hq1.le h2))
  have hz2 : ‖(z ^ p) ^ p - 1‖ ≤ invPrimeCubeRadius p := by
    have h := norm_one_add_pow_prime_sub_one_le hpC (u := z ^ p - 1) hz1 (pow_le_one₀ hq0.le hq1.le)
    rw [add_sub_cancel] at h
    unfold invPrimeCubeRadius
    refine h.trans (max_le (le_of_eq (by ring)) ?_)
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  rw [hz, ← pow_mul, ← pow_mul] at hz2
  rwa [show p ^ (k + 2) = p ^ k * (p * p) by ring]

def unitBallEmbeddingExtend (ι : ℤ_[p] →+* Cp) (x : ℚ_[p]) : Cp := if h : ‖x‖ ≤ 1 then ι ⟨x, h⟩ else 0

theorem norm_padicInt_ringHom_le_one (ι : ℤ_[p] →+* Cp) (hι : Continuous ι) (z : ℤ_[p]) : ‖ι z‖ ≤ 1 := by
  refine PadicInt.denseRange_natCast.induction_on z
    (isClosed_le (continuous_norm.comp hι) continuous_const) fun k => ?_
  rw [map_natCast]
  exact IsUltrametricDist.norm_natCast_le_one Cp k

theorem unitBallEmbeddingExtend_norm (ι : ℤ_[p] →+* Cp) (hι : Continuous ι) (x : ℚ_[p]) :
    ‖unitBallEmbeddingExtend ι x‖ ≤ 1 := by
  unfold unitBallEmbeddingExtend
  split_ifs with h
  · exact norm_padicInt_ringHom_le_one ι hι _
  · simp

theorem unitBallEmbeddingExtend_coe (ι : ℤ_[p] →+* Cp) (z : ℤ_[p]) : unitBallEmbeddingExtend ι (z : ℚ_[p]) = ι z := by
  unfold unitBallEmbeddingExtend
  rw [dif_pos z.2]
  rfl

theorem unitBallEmbeddingExtend_add (ι : ℤ_[p] →+* Cp) {x x' : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    unitBallEmbeddingExtend ι (x + x') = unitBallEmbeddingExtend ι x + unitBallEmbeddingExtend ι x' := by
  set z : ℤ_[p] := ⟨x, hx⟩ with hzd
  set z' : ℤ_[p] := ⟨x', hx'⟩ with hzd'
  have e : x + x' = ((z + z' : ℤ_[p]) : ℚ_[p]) := rfl
  have hz : unitBallEmbeddingExtend ι x = ι z := unitBallEmbeddingExtend_coe ι z
  have hz' : unitBallEmbeddingExtend ι x' = ι z' := unitBallEmbeddingExtend_coe ι z'
  rw [e, unitBallEmbeddingExtend_coe, map_add, hz, hz']

theorem unitBallEmbeddingExtend_int (ι : ℤ_[p] →+* Cp) (k : ℤ) : unitBallEmbeddingExtend ι (k : ℚ_[p]) = k := by
  have e : (k : ℚ_[p]) = ((k : ℤ_[p]) : ℚ_[p]) := by simp
  rw [e, unitBallEmbeddingExtend_coe, map_intCast]

theorem lin_ball (ι : ℤ_[p] →+* Cp) (hι : Continuous ι) {h : ℕ}
    (F : (Fin h → ℚ_[p]) →+ Cp) (hF : Continuous F) (v : Fin h → ℚ_[p]) (hv : ∀ i, ‖v i‖ ≤ 1) :
    F v = ∑ i, unitBallEmbeddingExtend ι (v i) * F (Pi.single i 1) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsing : Continuous fun x : ℚ_[p] => (Pi.single i x : Fin h → ℚ_[p]) := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Pi.single_eq_same]; exact continuous_id'
    · simpa [Pi.single_eq_of_ne hj] using continuous_const
  have hcoe : Continuous fun z : ℤ_[p] => (z : ℚ_[p]) := continuous_subtype_val
  have heq : (fun z : ℤ_[p] => F (Pi.single i (z : ℚ_[p]))) =
      fun z : ℤ_[p] => ι z * F (Pi.single i 1) := by
    refine PadicInt.denseRange_natCast.equalizer (hF.comp (hsing.comp hcoe))
      (hι.mul continuous_const) (funext fun k => ?_)
    simp only [Function.comp_apply, map_natCast]
    have e : (Pi.single i ((k : ℤ_[p]) : ℚ_[p]) : Fin h → ℚ_[p]) = k • Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [e, map_nsmul, nsmul_eq_mul]
  have := congrFun heq ⟨v i, hv i⟩
  rw [← unitBallEmbeddingExtend_coe ι ⟨v i, hv i⟩] at this
  exact this

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters
