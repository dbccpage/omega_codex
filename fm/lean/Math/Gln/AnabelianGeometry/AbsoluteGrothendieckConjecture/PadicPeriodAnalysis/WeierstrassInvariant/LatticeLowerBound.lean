import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem continuous_be : Continuous S.be := by
  unfold W4Base.be
  exact continuous_finsetSum _ fun j _ => (S.c_cont j).mul continuous_const

theorem continuous_lin_apply₃ (i : Fin S.g) : Continuous fun a => S.lin a i := by
  cases i using Fin.cases with
  | zero => simp only [W4Base.lin, Fin.cons_zero]; exact continuous_be S
  | succ l => simp only [W4Base.lin, Fin.cons_succ]; exact S.up_cont l

theorem gnorm_cont : Continuous S.gnorm := by
  have h : S.gnorm = fun a => Finset.univ.sup' Finset.univ_nonempty
      (fun i => S.rad i * ‖S.lin a i‖) := by
    funext a; rw [Finset.sup'_univ_eq_ciSup]; rfl
  rw [h]
  exact Continuous.finset_sup'_apply _ fun i _ => continuous_const.mul (continuous_lin_apply₃ S i).norm

theorem lin_nsmul₂ (n : ℕ) (a : padicRationalSpace p S.h) (i : Fin S.g) :
    S.lin (n • a) i = (n : Cp) * S.lin a i := by
  cases i using Fin.cases with
  | zero =>
    simp only [W4Base.lin, Fin.cons_zero]
    rw [W4Base.be, W4Base.be, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, nsmul_eq_mul, mul_assoc]
  | succ l =>
    simp only [W4Base.lin, Fin.cons_succ]
    rw [map_nsmul, nsmul_eq_mul]

theorem polydisc_rad_nonneg (i : Fin S.g) : 0 ≤ S.rad i := by
  cases i using Fin.cases with
  | zero => simp only [W4Base.rad, Fin.cons_zero]; exact norm_nonneg _
  | succ l => simp only [W4Base.rad, Fin.cons_succ]; exact norm_nonneg _

theorem gnorm_nsmul (n : ℕ) (a : padicRationalSpace p S.h) :
    S.gnorm (n • a) = ‖(n : Cp)‖ * S.gnorm a := by
  unfold W4Base.gnorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  congr 1; funext i
  rw [lin_nsmul₂, norm_mul]; ring

theorem gnorm_zero : S.gnorm 0 = 0 := by
  have h := gnorm_nsmul S 0 0
  rw [zero_smul, Nat.cast_zero, norm_zero, zero_mul] at h
  exact h

theorem ppow_smul (k : ℕ) (a : padicRationalSpace p S.h) :
    (p : ℚ_[p]) ^ k • a = (p ^ k : ℕ) • a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]

include S in
theorem norm_natCast_prime_pow (k : ℕ) : ‖((p ^ k : ℕ) : Cp)‖ = ((p : ℝ)⁻¹) ^ k := by
  rw [Nat.cast_pow, norm_pow, S.norm_p]

theorem gnorm_ppow (k : ℕ) (a : padicRationalSpace p S.h) :
    S.gnorm ((p : ℚ_[p]) ^ k • a) = ((p : ℝ)⁻¹) ^ k * S.gnorm a := by
  rw [ppow_smul, gnorm_nsmul, norm_natCast_prime_pow S]

theorem norm_c_prime_pow_smul (j : Fin (S.d + 1)) (k : ℕ) (a : padicRationalSpace p S.h) :
    ‖S.c j ((p : ℚ_[p]) ^ k • a)‖ = ((p : ℝ)⁻¹) ^ k * ‖S.c j a‖ := by
  rw [ppow_smul, map_nsmul, nsmul_eq_mul, norm_mul, norm_natCast_prime_pow S]

theorem isCompact_lat₂ (n : ℕ) : IsCompact (S.lat n : Set (padicRationalSpace p S.h)) := by
  have h : (S.lat n : Set (padicRationalSpace p S.h)) =
      Set.univ.pi (fun _ => Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ n)) := by
    ext a
    simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_closedBall_zero_iff]
    rfl
  rw [h]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem zero_lt_expConvergenceRadius : 0 < expConvergenceRadius p := by
  unfold expConvergenceRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem c_lower (hN : W4Norm S) : ∃ δ : ℝ, 0 < δ ∧ ∀ (a : padicRationalSpace p S.h) (ν : ℕ), 1 ≤ ν →
    (p : ℚ_[p]) ^ ν • a ∈ S.T → (p : ℚ_[p]) ^ (ν - 1) • a ∉ S.T →
    ∃ j, δ * (p : ℝ) ^ ν ≤ ‖S.c j a‖ := by
  obtain ⟨n0, hn0⟩ := hN.T_sub
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set K : Set (padicRationalSpace p S.h) := (S.lat n0 : Set _) ∩ {b | expConvergenceRadius p * (p : ℝ)⁻¹ ≤ S.gnorm b}
    with hKdef
  have hK : IsCompact K :=
    (isCompact_lat₂ S n0).inter_right (isClosed_le continuous_const (gnorm_cont S))
  have hmem : ∀ (a : padicRationalSpace p S.h) (ν : ℕ), 1 ≤ ν →
      (p : ℚ_[p]) ^ ν • a ∈ S.T → (p : ℚ_[p]) ^ (ν - 1) • a ∉ S.T →
      (p : ℚ_[p]) ^ ν • a ∈ K := by
    intro a ν hν hT hnT
    refine ⟨hn0 hT, ?_⟩
    have hnT' : expConvergenceRadius p ≤ S.gnorm ((p : ℚ_[p]) ^ (ν - 1) • a) := not_lt.mp hnT
    have he : (p : ℚ_[p]) ^ ν • a = (p : ℚ_[p]) ^ 1 • ((p : ℚ_[p]) ^ (ν - 1) • a) := by
      rw [smul_smul, ← pow_add]; congr 2; omega
    show expConvergenceRadius p * (p : ℝ)⁻¹ ≤ S.gnorm ((p : ℚ_[p]) ^ ν • a)
    rw [he, gnorm_ppow, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hnT' (inv_nonneg.mpr hp0.le)
  let φ : padicRationalSpace p S.h → ℝ := fun b => ∑ j, ‖S.c j b‖
  have hφ : Continuous φ := continuous_finsetSum _ fun j _ => (S.c_cont j).norm
  have hpos : ∀ b ∈ K, 0 < φ b := by
    intro b hb
    have hb0 : b ≠ 0 := by
      intro h0
      have h2 := hb.2
      simp only [Set.mem_ofPred_eq, h0, gnorm_zero] at h2
      have : 0 < expConvergenceRadius p * (p : ℝ)⁻¹ := mul_pos zero_lt_expConvergenceRadius (inv_pos.mpr hp0)
      linarith
    rcases (Finset.sum_nonneg fun j _ => norm_nonneg (S.c j b)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hb0; apply S.c_inj; intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (S.c j b)).mp h.symm j
        (Finset.mem_univ _)
      exact norm_eq_zero.mp this
  by_cases hKne : K.Nonempty
  · obtain ⟨b0, hb0, hmin⟩ := hK.exists_isMinOn hKne hφ.continuousOn
    have hd : (0 : ℝ) < S.d + 1 := by positivity
    refine ⟨φ b0 / (S.d + 1), div_pos (hpos b0 hb0) hd, ?_⟩
    intro a ν hν hT hnT
    have hb := hmem a ν hν hT hnT
    have hle : φ b0 ≤ φ ((p : ℚ_[p]) ^ ν • a) := hmin hb
    obtain ⟨j, hj⟩ : ∃ j, φ b0 / (S.d + 1) ≤ ‖S.c j ((p : ℚ_[p]) ^ ν • a)‖ := by
      by_contra hcon
      push Not at hcon
      have hlt : φ ((p : ℚ_[p]) ^ ν • a) < ∑ _j : Fin (S.d + 1), φ b0 / (S.d + 1) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hcon j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have : ((S.d + 1 : ℕ) : ℝ) * (φ b0 / (S.d + 1)) = φ b0 := by
        push_cast; field_simp
      linarith
    refine ⟨j, ?_⟩
    rw [norm_c_prime_pow_smul] at hj
    have hpk : (0 : ℝ) < (p : ℝ) ^ ν := pow_pos hp0 ν
    have : ((p : ℝ)⁻¹) ^ ν * (p : ℝ) ^ ν = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]
    calc φ b0 / (S.d + 1) * (p : ℝ) ^ ν
        ≤ ((p : ℝ)⁻¹) ^ ν * ‖S.c j a‖ * (p : ℝ) ^ ν := mul_le_mul_of_nonneg_right hj hpk.le
      _ = ‖S.c j a‖ := by rw [mul_right_comm, this, one_mul]
  · refine ⟨1, one_pos, ?_⟩
    intro a ν hν hT hnT
    exact absurd ⟨_, hmem a ν hν hT hnT⟩ hKne

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
