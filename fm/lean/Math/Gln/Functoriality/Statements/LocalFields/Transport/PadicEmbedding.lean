import Mathlib
open ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCorrespondence
namespace PadicEmbeddingLocalField
open scoped WithZero
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem exists_p : ∃ p : ℕ, p.Prime ∧ valuation K p < 1 := by
  let O := (valuation K).integer
  let k := IsLocalRing.ResidueField O
  let p := ringChar k
  have : CharP k p := ringChar.charP k
  have hp : p.Prime := CharP.char_is_prime k p
  refine ⟨p, hp, ?_⟩
  have h0 : IsLocalRing.residue O (p : O) = 0 := by rw [map_natCast]; exact CharP.cast_eq_zero k p
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h0
  simpa using h0

theorem v_nat (n : ℕ) : valuation K n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact ((valuation K).map_add _ _).trans (max_le ih (by simp))

theorem v_int (n : ℤ) : valuation K n ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact_mod_cast v_nat K m
  · push_cast; rw [Valuation.map_neg]; exact v_nat K m

theorem v_unit {p : ℕ} (hp : p.Prime) (hv : valuation K p < 1) (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    valuation K b = 1 := by
  obtain ⟨u, w, huw⟩ := ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).2 hb
  refine le_antisymm (v_int K b) (not_lt.1 fun hb1 => ?_)
  have h1 : ((u * p + w * b : ℤ) : K) = 1 := by rw [huw]; simp
  have h2 : valuation K ((u * p + w * b : ℤ) : K) < 1 := by
    push_cast
    refine lt_of_le_of_lt ((valuation K).map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int K u)) (by exact_mod_cast hv)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int K w)) hb1
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem one_lt_inv' {b : ValueGroupWithZero K} (h0 : b ≠ 0) (h : b < 1) : 1 < b⁻¹ := by
  by_contra h1; push Not at h1
  have : b⁻¹ * b ≤ 1 * b := by gcongr
  rw [inv_mul_cancel₀ h0, one_mul] at this
  exact absurd h (not_lt.2 this)

theorem pow_le' {n : ℕ} {b g : ValueGroupWithZero K} (h0 : b ≠ 0) (g0 : g ≠ 0) (h : g⁻¹ ≤ b⁻¹ ^ n) : b ^ n ≤ g := by
  rw [inv_pow] at h
  have h2 : g⁻¹ * (g * b ^ n) ≤ (b ^ n)⁻¹ * (g * b ^ n) := by gcongr
  rwa [inv_mul_cancel_left₀ g0, ← mul_assoc, mul_comm _ g, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0),
    mul_one] at h2

theorem pow_lt' {n : ℕ} {b g : ValueGroupWithZero K} (h0 : b ≠ 0) (h : b < 1) (h2 : b ^ n ≤ g) : b ^ (n + 1) < g := by
  refine lt_of_lt_of_le ?_ h2
  rw [pow_succ]
  by_contra h3; push Not at h3
  have : b ^ n * (b ^ n)⁻¹ ≤ b ^ n * b * (b ^ n)⁻¹ := by gcongr
  rw [mul_inv_cancel₀ (pow_ne_zero _ h0), mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul] at this
  exact absurd h (not_lt.2 this)

theorem arch {a : K} (h0 : a ≠ 0) (h1 : valuation K a < 1) (γ : (ValueGroupWithZero K)ˣ) :
    ∃ n : ℕ, 0 < n ∧ valuation K a ^ n < γ := by
  have : MulArchimedean (ValueGroupWithZero K) := isRankLeOne_iff_mulArchimedean.mp inferInstance
  have hb : valuation K a ≠ 0 := by simpa using h0
  obtain ⟨n, hn⟩ := MulArchimedean.arch (γ : ValueGroupWithZero K)⁻¹ (one_lt_inv' K hb h1)
  exact ⟨n + 1, n.succ_pos, pow_lt' K hb h1 (pow_le' K hb γ.ne_zero hn)⟩

theorem v_rat [CharZero K] {p : ℕ} [hp : Fact p.Prime] (hv : valuation K p < 1) (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq : padicNorm p q ≤ (p : ℚ) ^ (-(n : ℤ))) : valuation K (q : K) ≤ valuation K p ^ n := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : (p : ℚ) ^ (-(n : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
  have hnq : padicNorm p q = padicNorm p q.num / padicNorm p q.den := by
    conv_lhs => rw [← Rat.num_div_den q]
    exact padicNorm.div _ _
  by_cases hd : p ∣ q.den
  · exfalso
    have hnum : ¬ (p : ℤ) ∣ q.num := fun h => by
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.1 h
      have h2 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 hd
      rw [q.reduced.gcd_eq_one] at h2
      exact hp.out.ne_one (Nat.dvd_one.1 h2)
    have h1 : padicNorm p q.num = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have h2 : padicNorm p q.den ≤ 1 := padicNorm.of_nat _
    have h3 : 0 < padicNorm p q.den := by
      refine lt_of_le_of_ne (padicNorm.nonneg _) fun h => q.den_ne_zero ?_
      exact_mod_cast padicNorm.zero_of_padicNorm_eq_zero h.symm
    have h4 : 1 ≤ padicNorm p q := by rw [hnq, h1, le_div_iff₀ h3, one_mul]; exact h2
    linarith
  · have h1 : padicNorm p q.den = 1 := (padicNorm.nat_eq_one_iff _).2 hd
    rw [hnq, h1, div_one] at hq
    have h2 : ((p ^ n : ℕ) : ℤ) ∣ q.num := padicNorm.dvd_iff_norm_le.2 hq
    obtain ⟨m, hm⟩ := h2
    have hden : valuation K (q.den : K) = 1 := by
      have := v_unit K hp.out hv (q.den : ℤ) (fun h => hd (Int.natCast_dvd_natCast.1 h))
      simpa using this
    have hqK : (q : K) = (p : K) ^ n * (m : K) / (q.den : K) := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast [hm]
      ring
    rw [hqK, map_div₀, hden, div_one, map_mul, map_pow]
    exact mul_le_of_le_one_right' (v_int K m)

theorem unif_cont [CharZero K] {p : ℕ} [hp : Fact p.Prime] (hv : valuation K p < 1) :
    letI := IsTopologicalAddGroup.rightUniformSpace K
    UniformContinuous ((Rat.castHom K).comp (WithVal.equiv (Rat.padicValuation p)).toRingHom) := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  refine uniformContinuous_of_continuousAt_zero _ ?_
  have hind := (Padic.isUniformInducing_cast_withVal (p := p)).isInducing
  rw [ContinuousAt, hind.nhds_eq_comap, map_zero, map_zero]
  intro s hs
  obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff.1 hs
  obtain ⟨n, hn0, hn⟩ := arch K (a := (p : K)) (by exact_mod_cast hp.out.ne_zero) hv γ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine Filter.mem_comap.2 ⟨Metric.ball 0 ((p : ℝ) ^ (-(n : ℤ))), Metric.ball_mem_nhds _ (zpow_pos hp0 _),
    fun x hx => hγ ⟨_, ?_, zero_add _⟩⟩
  have hx' : ‖((WithVal.equiv (Rat.padicValuation p) x : ℚ) : ℚ_[p])‖ < (p : ℝ) ^ (-(n : ℤ)) := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  rw [Padic.eq_padicNorm] at hx'
  have hq : padicNorm p (WithVal.equiv (Rat.padicValuation p) x) ≤ (p : ℚ) ^ (-(n : ℤ)) := by
    rw [← Rat.cast_le (K := ℝ)]; push_cast; exact hx'.le
  exact lt_of_le_of_lt (v_rat K hv n hn0 _ hq) hn

theorem padic_emb [CharZero K] : ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* K), Continuous j ∧ j.Finite := by
  obtain ⟨p, hp, hv⟩ := exists_p K
  have hF : Fact p.Prime := ⟨hp⟩
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  have hu := unif_cont K hv
  have hd := (Padic.isDenseInducing_cast_withVal (p := p)).dense
  let j : ℚ_[p] →+* K := IsDenseInducing.extendRingHom Padic.isUniformInducing_cast_withVal hd hu
  have hj : Continuous j :=
    (uniformContinuous_uniformly_extend Padic.isUniformInducing_cast_withVal hd hu).continuous
  refine ⟨p, hF, j, hj, ?_⟩
  let : Algebra ℚ_[p] K := j.toAlgebra
  have : ContinuousSMul ℚ_[p] K := ⟨(hj.comp continuous_fst).mul continuous_snd⟩
  have : FiniteDimensional ℚ_[p] K := FiniteDimensional.of_locallyCompactSpace ℚ_[p]
  exact this
end PadicEmbeddingLocalField
end LocalCorrespondence
end
