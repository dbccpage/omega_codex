import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.TeichmullerPowers

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]

theorem norm_continuous_padicInt_hom_le_one (zp : ℤ_[p] →+* K) (hzp : Continuous zp) (x : ℤ_[p]) : ‖zp x‖ ≤ 1 := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_le (continuous_norm.comp hzp) continuous_const
  · intro n
    rw [map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one K n

variable [Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K)] [IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)]

theorem af1_one_add_pow (ω y : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p)) (m : ℕ) :
    ∃ z, (1 + ω * y) ^ m = 1 + ω * ((m : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p)) * y) + ω ^ 2 * z := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(m : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p)) * y ^ 2 + z + ω * z * y, ?_⟩
    rw [pow_succ, hz]
    push_cast
    ring

variable (ε : ℕ → K) (hε0 : ε 0 = 1) (hεs : ∀ n, ε (n + 1) ^ p = ε n)

theorem af1_kummer_W (hp0 : 0 < ‖(p : K)‖) (hp1 : ‖(p : K)‖ < 1) (hε1 : ε 1 ≠ 1)
    (zp : ℤ_[p] →+* K) (hzp : Continuous zp) (κ : ℤ_[p]) :
    ∃ B, teichmuller p (af1_E ε hε0 hεs κ) - 1 =
        af1_omega p (af1_flat ε (norm_epsilon_zero_le_one ε hε0 hεs) hεs) * B ∧
      fontaineThetaToField B = zp κ *
        fontaineThetaToField (teichmuller p (tiltPthRoot p (af1_flat ε (norm_epsilon_zero_le_one ε hε0 hεs) hεs)) - 1) := by
  set εb := af1_flat ε (norm_epsilon_zero_le_one ε hε0 hεs) hεs with hεb
  have hu : εb.untilt = 1 := by rw [hεb, af1_flat_untilt]; exact Subtype.ext hε0
  have hu1 : (tiltPthRoot p εb).untilt ≠ 1 := by
    rw [hεb, tiltPthRoot_flat_eq_flat_shift, af1_flat_untilt]
    intro h
    exact hε1 (congrArg Subtype.val h)
  obtain ⟨_, hω0, _, hkg, hker, ht⟩ := af1_omega_facts hp0 hp1 εb hu hu1
  set ω := af1_omega p εb with hωdef
  set c₁ := teichmuller p (tiltPthRoot p εb) - 1 with hc₁
  have hnzd := wittVector_mem_nonZeroDivisors_of_coeff_zero (ultrametricClosedUnitBallSubring K) p ω hω0
  have hθω : fontaineThetaToField ω = 0 := by rw [fontaineThetaToField_apply, hkg.1]; rfl
  have hθt : ∀ x, fontaineThetaToField (teichmuller p x) = ((x.untilt : ultrametricClosedUnitBallSubring K) : K) := fun x => by
    rw [fontaineThetaToField_apply, fontaineTheta_teichmuller]
  have hdiv : ∀ y, fontaineThetaToField y = 0 → ∃ B, y = ω * B := by
    intro y hy
    have : y ∈ span {ω} := by
      rw [← hker, RingHom.mem_ker]
      exact Subtype.ext hy
    obtain ⟨B, hB⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨B, by rw [← hB, mul_comm]⟩
  have huniq : ∀ B B', ω * B = ω * B' → B = B' := by
    intro B B' h
    have : (B - B') * ω = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).2 _ this)
  have hE1 : ∀ x, fontaineThetaToField (teichmuller p (af1_E ε hε0 hεs x)) = 1 := by
    intro x
    rw [hθt, af1_E_untilt]
    rfl
  have hB : ∀ x, ∃ B, teichmuller p (af1_E ε hε0 hεs x) - 1 = ω * B := fun x =>
    hdiv _ (by rw [map_sub, hE1, map_one, sub_self])
  have hθεb : fontaineThetaToField (teichmuller p εb) = 1 := by rw [hθt, hu]; rfl
  have hnat : ∀ N : ℕ, teichmuller p (af1_E ε hε0 hεs (N : ℤ_[p])) - 1 =
      ω * (c₁ * ∑ i ∈ Finset.range N, teichmuller p εb ^ i) ∧
      fontaineThetaToField (∑ i ∈ Finset.range N, teichmuller p εb ^ i) = N := by
    intro N
    refine ⟨?_, ?_⟩
    · rw [af1_E_nat, map_pow, ← geom_sum_mul, ht]
      ring
    · rw [map_sum]
      simp only [map_pow, hθεb, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
  obtain ⟨B, hBκ⟩ := hB κ
  refine ⟨B, hBκ, ?_⟩
  have hD : ∀ k : ℕ, ‖fontaineThetaToField B - zp κ * fontaineThetaToField c₁‖ ≤ ‖(p : K)‖ ^ k := by
    intro k
    have hmem : κ - ((PadicInt.toZModPow k κ).val : ℤ_[p]) ∈ span {(p : ℤ_[p]) ^ k} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
        sub_self]
    obtain ⟨κ', hκ'⟩ := Ideal.mem_span_singleton'.mp hmem
    set N := (PadicInt.toZModPow k κ).val with hN
    have hκ : κ = (N : ℤ_[p]) + ((p ^ k : ℕ) : ℤ_[p]) * κ' := by
      push_cast
      linear_combination -hκ'
    have hEκ : af1_E ε hε0 hεs κ = af1_E ε hε0 hεs (N : ℤ_[p]) * af1_E ε hε0 hεs κ' ^ (p ^ k) := by
      rw [← af1_E_nsmul, ← af1_E_add, ← hκ]
    obtain ⟨B', hB'⟩ := hB κ'
    obtain ⟨z, hz⟩ := af1_one_add_pow ω B' (p ^ k)
    obtain ⟨hN1, hN2⟩ := hnat N
    set S := ∑ i ∈ Finset.range N, teichmuller p εb ^ i with hS
    have hexp : teichmuller p (af1_E ε hε0 hεs κ) - 1 = ω * (c₁ * S +
        ((p ^ k : ℕ) : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p)) * B' + ω * z +
        ω * (c₁ * S) * (((p ^ k : ℕ) : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p)) * B' + ω * z)) := by
      have e1 : teichmuller p (af1_E ε hε0 hεs (N : ℤ_[p])) = 1 + ω * (c₁ * S) := by
        linear_combination hN1
      have e2 : teichmuller p (af1_E ε hε0 hεs κ') = 1 + ω * B' := by linear_combination hB'
      rw [hEκ, map_mul, map_pow, e1, e2, hz]
      ring
    have hBeq := huniq _ _ (hBκ.symm.trans hexp)
    have hθB : fontaineThetaToField B = N * fontaineThetaToField c₁ + (p : K) ^ k * fontaineThetaToField B' := by
      rw [hBeq]
      simp only [map_add, map_mul, map_natCast, hθω, zero_mul, add_zero]
      rw [hN2]
      push_cast
      ring
    have hzpκ : zp κ = N + (p : K) ^ k * zp κ' := by
      rw [hκ, map_add, map_mul, map_natCast, map_natCast]
      push_cast
      ring
    have : fontaineThetaToField B - zp κ * fontaineThetaToField c₁ = (p : K) ^ k * (fontaineThetaToField B' - zp κ' * fontaineThetaToField c₁) := by
      rw [hθB, hzpκ]
      ring
    rw [this, norm_mul, norm_pow]
    apply mul_le_of_le_one_right (by positivity)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_fontaineThetaToField_le_one _) ?_)
    rw [norm_neg, norm_mul]
    exact mul_le_one₀ (norm_continuous_padicInt_hom_le_one zp hzp κ') (norm_nonneg _) (norm_fontaineThetaToField_le_one _)
  have h0 : ‖fontaineThetaToField B - zp κ * fontaineThetaToField c₁‖ ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1) (Filter.Eventually.of_forall hD)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end

end AbsoluteGrothendieck.GaussFields.H1
