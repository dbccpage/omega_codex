import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.Specialisation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.NormGap

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem tate_bound_at_level_atEveryPrime (i : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n a, ¬ D.InLevelSublattice n a → ∀ u ∈ D.F, ∀ e : ℝ, 0 ≤ e →
    (∀ σ : D.Γ, D.InLevelSublattice n (D.act σ a - a) → ‖D.ck σ ^ (i + 1) * σ • u - u‖ * D.r n ^ (i + 1) ≤ e) →
    ‖u‖ * D.r n ^ (i + 1) ≤ C * (D.r n * ‖D.β a‖) * e := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hom := expConvergenceRadius_pos₂ p
  obtain ⟨cT, hT⟩ := D.tf (i + 1) (by omega)
  obtain ⟨Q, hQ, hact⟩ := exists_norm_beta_act_sub_le_atEveryPrime D
  have hcT : 0 < (p : ℝ) ^ cT := Real.rpow_pos_of_pos hp0 _
  refine ⟨(p : ℝ) ^ cT * (p * (Q + 1) / expConvergenceRadius p), by positivity, fun n a ha u hu e he hσ => ?_⟩
  have hr := D.r_pos n
  have hri := pow_pos hr (i + 1)
  have hX : expConvergenceRadius p ≤ D.r n * ‖D.β a‖ := not_lt.1 ha
  have hX0 := hom.trans_le hX
  obtain ⟨ν, h1, h2⟩ := exists_nat_pow_near (x := (Q + 1) * (D.r n * ‖D.β a‖) / expConvergenceRadius p)
    (by rw [le_div_iff₀ hom]; nlinarith) hp1
  have hb := hT (ν + 1) u hu (e / D.r n ^ (i + 1)) fun σ hs _ => by
    rw [le_div_iff₀ hri]
    refine hσ σ ?_
    have h3 := hact σ _ (by positivity) hs a
    rw [zpow_neg, zpow_natCast] at h3
    have hP : (0 : ℝ) < (p : ℝ) ^ (ν + 1) := by positivity
    rw [div_lt_iff₀ hom] at h2
    show D.r n * _ < _
    calc D.r n * ‖D.β (D.act σ a - a)‖ ≤ D.r n * (Q * ((p : ℝ) ^ (ν + 1))⁻¹ * ‖D.β a‖) := by gcongr
      _ = Q * (D.r n * ‖D.β a‖) / (p : ℝ) ^ (ν + 1) := by ring
      _ < expConvergenceRadius p := by rw [div_lt_iff₀ hP]; nlinarith
  rw [Real.rpow_add hp0, Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ hri] at hb
  calc _ ≤ (p : ℝ) ^ (ν + 1) * (p : ℝ) ^ cT * e := hb
    _ = (p : ℝ) ^ cT * (p * (p : ℝ) ^ ν) * e := by ring
    _ ≤ (p : ℝ) ^ cT * (p * ((Q + 1) * (D.r n * ‖D.β a‖) / expConvergenceRadius p)) * e := by gcongr
    _ = _ := by ring

theorem one_le_mul_of_almost_invariant_atEveryPrime : ∃ A : ℝ, 0 ≤ A ∧ ∀ n a, ¬ D.InLevelSublattice n a → ∀ g k : IteratedPowerSeries D.K, D.IsConvergentOverSubfield n g → D.IsConvergentOverSubfield n k →
    0 < D.ga n g → 0 < D.ga n k → ∀ ε : ℝ, 0 ≤ ε → ε < 1 → (∀ σ : D.Γ, D.InLevelSublattice n (D.act σ a - a) →
      D.ga n (D.a2 σ g * D.br (D.act σ a - a) * k - g * D.a2 σ k) ≤ ε * (D.ga n g * D.ga n k)) →
    1 ≤ A * ε := by
  have hom := expConvergenceRadius_pos₂ p
  have hL1 : 1 ≤ 1 / expConvergenceRadius p := by rw [le_div_iff₀ hom, one_mul]; exact (expConvergenceRadius_lt_one₂ p).le
  choose C hC hCb using tate_bound_at_level_atEveryPrime D
  obtain ⟨X0, hX0, hgap⟩ := exists_norm_gap_above_expConvergenceRadius_atEveryPrime D
  obtain ⟨N, -, hN⟩ := exp_big (L := D.K) D.norm_p hX0
  have hS : 0 ≤ ∑ j ∈ Finset.range N, C j := Finset.sum_nonneg fun j _ => (hC j).le
  generalize hLb : 1 / expConvergenceRadius p = Lb at hL1
  have hL0 : 0 < Lb := by linarith
  have hK : 0 ≤ (∑ j ∈ Finset.range N, C j) * Lb ^ N * Lb ^ N := by positivity
  have hC0 := hC 0
  refine ⟨C 0 + (∑ j ∈ Finset.range N, C j) * Lb ^ N * Lb ^ N, by positivity,
    fun n a ha g k hg hk hg0 hk0 ε hε0 hε hyp => ?_⟩
  rw [add_mul]
  by_cases hX : 1 < D.r n * ‖D.β a‖
  · obtain ⟨u, huF, h1, -, h3⟩ := exists_one_variable_almost_invariant_atEveryPrime D n a hg hk hg0 hk0 hε hyp (le_max_left 1 _) (le_max_right _ _)
    have h4 := hCb 0 n a ha (u 1) (huF 1) ε hε0 fun σ hσ => (h3 σ hσ).1
    rw [zero_add, h1 hX] at h4
    have h5 : 1 ≤ C 0 * ε := le_of_mul_le_mul_right (a := D.r n * ‖D.β a‖) (by linarith) (by linarith)
    have := mul_nonneg hK hε0
    linarith
  · rw [not_lt] at hX
    obtain ⟨u, huF, -, h2, h3⟩ := exists_one_variable_almost_invariant_atEveryPrime D n a hg hk hg0 hk0 hε hyp hL1
      (by rw [← hLb]; exact div_le_div_of_nonneg_right hX hom.le)
    obtain ⟨j, hj1, hjN, hj⟩ := h2 N fun b hb => hN b (hb ▸ hgap n a ha)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h4 := hCb i n a ha (u (i + 1)) (huF _) _ (by positivity) fun σ hσ => (h3 σ hσ).2 (i + 1)
    have h5 : C i ≤ ∑ j ∈ Finset.range N, C j :=
      Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_range.2 (by omega))
    have h6 : Lb ^ (i + 1) ≤ Lb ^ N := pow_le_pow_right₀ hL1 hjN
    have h7 : C i * (D.r n * ‖D.β a‖) * (Lb ^ (i + 1) * ε) ≤ (∑ j ∈ Finset.range N, C j) * 1 * (Lb ^ N * ε) := by
      have := D.r_pos n
      gcongr
    have h8 := hj.le.trans (mul_le_mul_of_nonneg_right (h4.trans h7) (by positivity))
    have := mul_nonneg hC0.le hε0
    linarith

theorem almostInvariantSmall_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : AlmostInvariantFunctionsSmallAtEveryPrime p := by
  intro h D
  obtain ⟨A, hA, hlow⟩ := one_le_mul_of_almost_invariant_atEveryPrime D
  refine ⟨1 + A, fun n a ha g k hg hk hk0 ε hyp => ?_⟩
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  have hkp : 0 < D.ga n k :=
    lt_of_le_of_ne (g2_nonneg hr hρ k) fun e => hk0 ((g2_eq_zero hr hρ hk.1).1 e.symm)
  have hε0 : 0 ≤ ε := by
    have h1 := (g2_nonneg hr hρ _).trans (hyp 1 (by
      rw [map_one]
      show D.InLevelSublattice n (a - a)
      rw [sub_self]; exact (D.Tn_zero_add_neg_act n).1))
    exact nonneg_of_mul_nonneg_left h1 (pow_pos hkp 2)
  have h0 : 0 ≤ ε * D.ga n k := mul_nonneg hε0 hkp.le
  have h1 := mul_nonneg hA h0
  by_cases hb : D.ga n g ≤ ε * D.ga n k
  · linarith
  rw [not_le] at hb
  have hgp : 0 < D.ga n g := h0.trans_lt hb
  have h2 := hlow n a ha g k hg hk hgp hkp (ε * D.ga n k / D.ga n g) (div_nonneg h0 hgp.le)
    ((div_lt_one hgp).2 hb) fun σ hσ => (hyp σ hσ).trans (le_of_eq (by field_simp))
  rw [← mul_div_assoc, le_div_iff₀ hgp] at h2
  linarith

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
