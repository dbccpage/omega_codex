import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Filter Topology

universe u w

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem norm_natCast_eq_one_of_not_dvd₂ {p m : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K m) ?_
  by_contra h
  push Not at h
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hK : (a : K) * (p : K) + (b : K) * (m : K) = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have h1 : ‖(a : K) * (p : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(a : K)‖ * ‖(p : K)‖ ≤ 1 * ‖(p : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K a
      _ < 1 := by simpa using hpK
  have h2 : ‖(b : K) * (m : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(b : K)‖ * ‖(m : K)‖ ≤ 1 * ‖(m : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K b
      _ < 1 := by simpa using h
  have := IsUltrametricDist.norm_add_le_max ((a : K) * (p : K)) ((b : K) * (m : K))
  rw [hK, norm_one] at this
  exact absurd this (not_le.2 (max_lt h1 h2))

theorem norm_factorial_ge {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) :
    ((p : ℝ) ^ k)⁻¹ ≤ ‖((k.factorial : ℕ) : K)‖ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpK1 : ‖(p : K)‖ < 1 := by rw [hpK]; exact inv_lt_one_of_one_lt₀ hp1
  set n := k.factorial
  have hn : n ≠ 0 := Nat.factorial_ne_zero k
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n p
  have hnd : ¬ p ∣ ordCompl[p] n := Nat.not_dvd_ordCompl hp hn
  have hval : n.factorization p ≤ k := by
    rw [Nat.factorization_def n hp]; exact padicValNat_factorial_le (p := p) k
  have : ‖(n : K)‖ = ((p : ℝ)⁻¹) ^ (n.factorization p) := by
    conv_lhs => rw [← hdec]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hpK,
      norm_natCast_eq_one_of_not_dvd₂ hp hpK1 hnd, mul_one]
  rw [this, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le hval)

theorem cast_factorial_ne_zero_of_norm_prime {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) :
    ((k.factorial : ℕ) : K) ≠ 0 := by
  intro h
  have := norm_factorial_ge hp hpK k
  rw [h, norm_zero] at this
  have : (0 : ℝ) < ((p : ℝ) ^ k)⁻¹ := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  linarith

theorem norm_factorial_inv_le {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (k : ℕ) : ‖((k.factorial : ℕ) : K)⁻¹‖ ≤ (p : ℝ) ^ k := by
  rw [norm_inv]
  have h := norm_factorial_ge hp hpK k
  have hpos : (0 : ℝ) < ((p : ℝ) ^ k)⁻¹ := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc ‖((k.factorial : ℕ) : K)‖⁻¹ ≤ (((p : ℝ) ^ k)⁻¹)⁻¹ := inv_anti₀ hpos h
    _ = (p : ℝ) ^ k := inv_inv _

theorem pow_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    (A : X →L[K] X) {r : ℝ} (hA : ‖A‖ ≤ r) (k : ℕ) (x : X) :
    ‖(A ^ k) x‖ ≤ r ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    calc ‖A ((A ^ k) x)‖ ≤ ‖A‖ * ‖(A ^ k) x‖ := A.le_opNorm _
      _ ≤ r * (r ^ k * ‖x‖) := by
          gcongr
          · exact (norm_nonneg _).trans hA
      _ = r ^ (k + 1) * ‖x‖ := by ring

theorem mul_pow_succ_eq_of_commutator_eq_one {R : Type*} [Ring R] (na σ : R) (h : na * σ = 1 + σ * na) (k : ℕ) :
    na * σ ^ (k + 1) = σ ^ (k + 1) * na + ((k + 1 : ℕ) : R) * σ ^ k := by
  induction k with
  | zero => simp [h, add_comm]
  | succ k ih =>
    calc na * σ ^ (k + 1 + 1) = (na * σ ^ (k + 1)) * σ := by rw [pow_succ, mul_assoc]
      _ = σ ^ (k + 1) * (na * σ) + ((k + 1 : ℕ) : R) * σ ^ (k + 1) := by
          rw [ih, add_mul, mul_assoc, mul_assoc, ← pow_succ]
      _ = σ ^ (k + 1 + 1) * na + ((k + 1 + 1 : ℕ) : R) * σ ^ (k + 1) := by
          rw [h, mul_add, mul_one, ← mul_assoc, ← pow_succ]
          push_cast
          simp only [add_mul, one_mul]
          abel

theorem comm_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    (na σ : X →L[K] X) (h : na * σ = 1 + σ * na) (k : ℕ) (x : X) :
    na ((σ ^ (k + 1)) x) = (σ ^ (k + 1)) (na x) + ((k + 1 : ℕ) : K) • (σ ^ k) x := by
  have h1 := congrArg (fun A : X →L[K] X => A x) (mul_pow_succ_eq_of_commutator_eq_one na σ h k)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply] at h1
  rw [h1, Nat.cast_smul_eq_nsmul]
  congr 1

end

section TaylorProjector

variable (K : Type u) [NontriviallyNormedField K]

theorem taylorProjectorTheorem_proof : taylorProjectorTheorem.{u, w} K := by
  intro _ p hp hpK X _ _ _ na σ a hcomm hσ v hv t
  have hP1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  set P : ℝ := (p : ℝ) with hPdef
  have hP0 : (0 : ℝ) < P := by linarith
  set s : ℝ := P ^ (a + 1 / 2) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hP0 _
  obtain ⟨C, hC⟩ := hv s (Real.rpow_lt_rpow_of_exponent_lt hP1 (by linarith))
  have hC0 : 0 ≤ C := by
    have := hC 0
    simp only [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  set r : ℝ := P ^ (-a - 2) with hr
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos hP0 _).le
  set ρ : ℝ := P ^ (-(1 / 2 : ℝ)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos hP0 _).le
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hP1 (by norm_num)
  have hPrs : P * r * s = ρ := by
    rw [hr, hs, hρ]
    conv_lhs => rw [show P * P ^ (-a - 2) = P ^ (1 + (-a - 2)) by
      rw [Real.rpow_add hP0, Real.rpow_one]]
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  set c : ℕ → K := fun k => (-1 : K) ^ k * ((k.factorial : ℕ) : K)⁻¹ with hc
  have ht_eq : ∀ k, t k = c k • (σ ^ k) ((na ^ k) v) := fun k => rfl
  have hcn : ∀ k, ‖c k‖ ≤ P ^ k := by
    intro k
    simp only [hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_factorial_inv_le hp hpK k
  have hbd : ∀ k j, ‖c k • (σ ^ k) ((na ^ (k + j)) v)‖ ≤ C * s ^ j * ρ ^ k := by
    intro k j
    rw [norm_smul]
    calc ‖c k‖ * ‖(σ ^ k) ((na ^ (k + j)) v)‖ ≤ P ^ k * (r ^ k * (C * s ^ (k + j))) := by
          gcongr
          · exact hcn k
          · exact (pow_apply_le σ hσ k _).trans (by gcongr; exact hC _)
      _ = C * s ^ j * (P * r * s) ^ k := by ring
      _ = C * s ^ j * ρ ^ k := by rw [hPrs]
  have hgeo : Summable (fun k : ℕ => C * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  have ht : Summable t := by
    refine Summable.of_norm_bounded hgeo (fun k => ?_)
    have := hbd k 0
    simp only [add_zero, pow_zero, mul_one] at this
    rw [ht_eq]
    exact this
  refine ⟨ht, ?_, ?_⟩
  ·
    set u : ℕ → X := fun n => c n • (σ ^ n) ((na ^ (n + 1)) v) with hu
    have hstep : ∀ n : ℕ, c (n + 1) * ((n + 1 : ℕ) : K) = -c n := by
      intro n
      have hfs := cast_factorial_ne_zero_of_norm_prime hp hpK (n + 1)
      rw [Nat.factorial_succ, Nat.cast_mul] at hfs
      have hn1 := left_ne_zero_of_mul hfs
      have hn0 := right_ne_zero_of_mul hfs
      simp only [hc, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ]
      field_simp
    have hna_t : ∀ n : ℕ, na (t (n + 1)) =
        u (n + 1) + (c (n + 1) * ((n + 1 : ℕ) : K)) • (σ ^ n) ((na ^ (n + 1)) v) := by
      intro n
      rw [ht_eq, map_smul, comm_pow_apply na σ hcomm n, smul_add]
      congr 1
      swap
      · exact (smul_smul _ _ _)
      show c (n + 1) • (σ ^ (n + 1)) (na ((na ^ (n + 1)) v)) =
        c (n + 1) • (σ ^ (n + 1)) ((na ^ (n + 1 + 1)) v)
      rw [pow_succ' na (n + 1), ContinuousLinearMap.mul_apply]
    have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), na (t k) = u n := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, ht_eq, hu, map_smul, zero_add,
          pow_zero, pow_one, ContinuousLinearMap.one_apply]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hna_t, hstep, neg_smul]
        abel
    have hlim1 : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), na (t k)) atTop
        (𝓝 (na (∑' k, t k))) :=
      (tendsto_add_atTop_iff_nat 1).2 (ht.hasSum.mapL na).tendsto_sum_nat
    have hg0 : Tendsto (fun n : ℕ => C * s ^ 1 * ρ ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C * s ^ 1)
      rwa [mul_zero] at this
    have hlim2 : Tendsto u atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hbd n 1) hg0
    simp only [hpart] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  ·
    set w : ℕ → X := fun k => c (k + 1) • (σ ^ k) ((na ^ (k + 1)) v) with hw
    have hwS : Summable w := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (C * s * P))
        (fun k => ?_)
      rw [hw, norm_smul]
      calc ‖c (k + 1)‖ * ‖(σ ^ k) ((na ^ (k + 1)) v)‖ ≤ P ^ (k + 1) * (r ^ k * (C * s ^ (k + 1))) := by
            gcongr
            · exact hcn _
            · exact (pow_apply_le σ hσ k _).trans (by gcongr; exact hC _)
        _ = C * s * P * (P * r * s) ^ k := by ring
        _ = C * s * P * ρ ^ k := by rw [hPrs]
    have htw : ∀ k, t (k + 1) = σ (w k) := by
      intro k
      rw [ht_eq]
      show c (k + 1) • (σ ^ (k + 1)) ((na ^ (k + 1)) v) = σ (c (k + 1) • (σ ^ k) ((na ^ (k + 1)) v))
      rw [map_smul, pow_succ' σ k, ContinuousLinearMap.mul_apply]
    have ht0 : t 0 = v := by
      rw [ht_eq]; simp [hc]
    refine ⟨∑' k, w k, ?_⟩
    rw [ht.tsum_eq_zero_add, ContinuousLinearMap.map_tsum σ hwS, ht0]
    simp only [htw]
    abel

end TaylorProjector

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
