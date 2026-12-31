import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.Traces

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem isIntegralOverBase_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p])
    (hf : ∀ i ∈ s, isIntegralOverBase (f i)) : isIntegralOverBase (∑ i ∈ s, f i) :=
  (mem_integralClosure_iff _ _).1
    (Subalgebra.sum_mem _ fun i hi => (mem_integralClosure_iff _ _).2 (hf i hi))

section Lev

variable {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]}
  (hadd : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) {γ : padicInertiaSubgroup p} (hγ : γ ∈ H) (hg : g γ = 1)
include hadd hγ hg

theorem levelOrbitSum_fix {m : ℕ} {x : ℂ_[p]} (hx : isIntegralOverBase x)
    (hfx : isFixedAtHomLevel H g (m + 1) x) :
    isIntegralOverBase (levelOrbitSum γ m x) ∧ isFixedAtHomLevel H g m (levelOrbitSum γ m x) := by
  have huH : γ ^ p ^ m ∈ H := H.pow_mem hγ _
  refine ⟨isIntegralOverBase_sum _ _ fun k _ => isIntegralOverBase_smul _ hx, ?_⟩
  have hu : (γ ^ p ^ m) • levelOrbitSum γ m x = levelOrbitSum γ m x := by
    have h := smul_levelOrbitSum_sub γ m x
    have hfix : (γ ^ p ^ (m + 1)) • x = x := by
      apply hfx _ (H.pow_mem hγ _)
      rw [additiveHom_pow_eq_natCast_mul hadd hγ, hg, mul_one]; push_cast; exact dvd_rfl
    rw [hfix, sub_self] at h
    exact sub_eq_zero.1 h
  have hj : ∀ j : ℕ, ((γ ^ p ^ m) ^ j) • levelOrbitSum γ m x = levelOrbitSum γ m x := by
    intro j
    induction j with
    | zero => rw [pow_zero, inertia_one_smul_padicComplex]
    | succ j ih => rw [pow_succ, inertia_mul_smul_padicComplex, hu, ih]
  intro τ hτ hd
  obtain ⟨j, -, h, hh, hdh, rfl⟩ := exists_level_subgroup_decomposition hadd hγ hg hτ hd
  have hhN : h • levelOrbitSum γ m x = levelOrbitSum γ m x := by
    simp only [levelOrbitSum, inertia_smul_sum_padicComplex]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact isFixedAtHomLevel_smul hadd hfx (H.pow_mem huH k) h hh hdh
  rw [inertia_mul_smul_padicComplex, hhN, hj]

theorem levelOrbitSum_norm {m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hB : levelDisplacementBound H g γ m ρ) {x : ℂ_[p]}
    (hx : isIntegralOverBase x) (hfx : isFixedAtHomLevel H g (m + 1) x) :
    ‖levelOrbitSum γ m x‖ ≤ max ρ (p : ℝ)⁻¹ * ‖x‖ := by
  have e : levelOrbitSum γ m x = ∑ k ∈ Finset.range p, (((γ ^ p ^ m) ^ k) • x - x) + (p : ℂ_[p]) * x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, levelOrbitSum]
    ring
  rw [e]
  refine padicComplex_norm_add_le_of_le₂ ?_ ?_
  · refine padicComplex_norm_sum_le_of_le _ _ (mul_nonneg (le_max_of_le_left hρ0) (norm_nonneg _)) fun k _ => ?_
    exact (norm_pow_smul_sub_le_norm_smul_sub _ x k).trans ((hB x hx hfx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  · rw [norm_mul, padicComplex_norm_prime_eq_inv₃]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem iteratedLevelTrace_bound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρp : (p : ℝ)⁻¹ ≤ ρ)
    (hB : ∀ m, levelDisplacementBound H g γ m ρ) :
    ∀ m x, isIntegralOverBase x → isFixedAtHomLevel H g m x → ‖iteratedLevelTrace γ m x‖ ≤ ρ ^ m * ‖x‖ := by
  intro m
  induction m with
  | zero => intro x _ _; simp [iteratedLevelTrace]
  | succ m ih =>
    intro x hx hfx
    obtain ⟨h1, h2⟩ := levelOrbitSum_fix hadd hγ hg hx hfx
    rw [iteratedLevelTrace]
    calc ‖iteratedLevelTrace γ m (levelOrbitSum γ m x)‖ ≤ ρ ^ m * ‖levelOrbitSum γ m x‖ := ih _ h1 h2
      _ ≤ ρ ^ m * (ρ * ‖x‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _)
          have := levelOrbitSum_norm hadd hγ hg hρ0 (hB m) hx hfx
          rwa [max_eq_left hρp] at this
      _ = ρ ^ (m + 1) * ‖x‖ := by ring

theorem not_coboundary_of_normalized_hom
    (hopen : IsOpen ((homLevelSubgroup hadd 1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p))) {v : ℂ_[p]}
    (hv : ∀ τ ∈ H, τ • v - v = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (g τ)) : False := by
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨r0, hr00, hr01, hB0⟩ := exists_levelDisplacementBound_zero hadd hγ hg hopen
  set ρ := max r0 (p : ℝ)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hr00
  have hρ1 : ρ < 1 := max_lt hr01 (inv_lt_one_of_one_lt₀ hp1)
  have hρp : (p : ℝ)⁻¹ ≤ ρ := le_max_right _ _
  have hBall : ∀ m, levelDisplacementBound H g γ m ρ := by
    intro m
    induction m with
    | zero => exact levelDisplacementBound_mono hB0 (le_max_left _ _)
    | succ m ih =>
      have := levelDisplacementBound_succ hadd hγ hg ih hρ0 hρ1.le
      rwa [max_eq_left hρp] at this
  have hT := iteratedLevelTrace_bound hadd hγ hg hρ0 hρp hBall
  have hp2 : (0 : ℝ) < ((p : ℝ) ^ 2)⁻¹ := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hp2 hρ1
  set ε : ℝ := ((p : ℝ) ^ m)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hεp : ε ≤ (p : ℝ) ^ 2 * ε := le_mul_of_one_le_left hε0.le (one_le_pow₀ hp1.le)
  obtain ⟨x, hxa, hxv⟩ := completedMaxUnramified_dense v ε hε0
  have hx : isIntegralOverBase x := hxa.isIntegral
  have hgτ : ∀ τ ∈ homLevelSubgroup hadd m, ‖τ • v - v‖ ≤ ε := by
    intro τ hτ
    rw [hv τ hτ.1, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, hε, ← zpow_natCast, ← zpow_neg]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 hτ.2)
  have hK : ∀ τ ∈ homLevelSubgroup hadd m, ‖τ • x - x‖ ≤ ε := by
    intro τ hτ
    have e : τ • x - x = τ • (x - v) + (τ • v - v) + (v - x) := by
      rw [inertia_smul_sub_padicComplex]; ring
    rw [e]
    refine padicComplex_norm_add_le_of_le₂ (padicComplex_norm_add_le_of_le₂ ?_ (hgτ τ hτ)) ?_
    · rw [norm_inertia_smul_padicComplex, norm_sub_rev]; exact hxv.le
    · exact hxv.le
  obtain ⟨y, hy, hyfix, hxy⟩ := exists_fixed_integral_norm_sub_le (homLevelSubgroup hadd m) ε hx hK
  have hfy : isFixedAtHomLevel H g m y := (isFixedAtHomLevel_iff hadd).2 hyfix
  have hyv : ‖y - v‖ ≤ (p : ℝ) ^ 2 * ε := by
    have e : y - v = -(x - y) + (x - v) := by ring
    rw [e]
    refine padicComplex_norm_add_le_of_le₂ (by rw [norm_neg]; exact hxy) ?_
    rw [norm_sub_rev]; exact hxv.le.trans hεp
  have hγv : γ • v - v = 1 := by rw [hv γ hγ, hg, map_one]
  set er := γ • y - y - 1 with her
  have her_alg : isIntegralOverBase er :=
    IsIntegral.sub (IsIntegral.sub (isIntegralOverBase_smul γ hy) hy) isIntegral_one
  have her_fix : isFixedAtHomLevel H g m er :=
    isFixedAtHomLevel_sub (isFixedAtHomLevel_sub (isFixedAtHomLevel_smul hadd hfy hγ) hfy) isFixedAtHomLevel_one
  have her_norm : ‖er‖ ≤ (p : ℝ) ^ 2 * ε := by
    have e : er = γ • (y - v) - (y - v) + (γ • v - v - 1) := by
      rw [her, inertia_smul_sub_padicComplex]; ring
    rw [e, hγv, sub_self, add_zero]
    exact padicComplex_norm_sub_le_of_le (by rw [norm_inertia_smul_padicComplex]; exact hyv) hyv
  have hTer : iteratedLevelTrace γ m er = -((p : ℂ_[p]) ^ m) := by
    have hfixu : (γ ^ p ^ m) • y = y := by
      apply hfy _ (H.pow_mem hγ _)
      rw [additiveHom_pow_eq_natCast_mul hadd hγ, hg, mul_one]; push_cast; exact dvd_rfl
    have h1 := iteratedLevelTrace_smul_sub γ m y
    have h2 := iteratedLevelTrace_nat γ m 1
    rw [Nat.cast_one, one_mul] at h2
    rw [her, iteratedLevelTrace_sub, iteratedLevelTrace_sub, h2, h1, hfixu, sub_self]
    ring
  have hbd := hT m er her_alg her_fix
  rw [hTer, norm_neg, norm_pow, padicComplex_norm_prime_eq_inv₃, inv_pow, ← hε] at hbd
  have : ε ≤ ρ ^ m * ((p : ℝ) ^ 2 * ε) := hbd.trans
    (mul_le_mul_of_nonneg_left her_norm (pow_nonneg hρ0 _))
  have hlt : ρ ^ m * ((p : ℝ) ^ 2 * ε) < ε := by
    have hp2' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    calc ρ ^ m * ((p : ℝ) ^ 2 * ε) = (ρ ^ m * (p : ℝ) ^ 2) * ε := by ring
      _ < 1 * ε := by
          refine mul_lt_mul_of_pos_right ?_ hε0
          calc ρ ^ m * (p : ℝ) ^ 2 < ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ 2 :=
                mul_lt_mul_of_pos_right hm hp2'
            _ = 1 := inv_mul_cancel₀ hp2'.ne'
      _ = ε := one_mul ε
  linarith

end Lev

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
