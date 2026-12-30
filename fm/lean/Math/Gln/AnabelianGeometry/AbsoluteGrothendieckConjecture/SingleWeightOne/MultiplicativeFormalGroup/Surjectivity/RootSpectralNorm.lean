import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.GaussNormCompleteness

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem expConvergenceRadius_lt_one : expConvergenceRadius p < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  unfold expConvergenceRadius
  apply Real.rpow_lt_one_of_one_lt_of_neg hp
  have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  exact div_neg_of_neg_of_pos (by norm_num) this

theorem expConvergenceRadius_pow_sub_one : expConvergenceRadius p ^ (p - 1) = (p : ℝ)⁻¹ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  unfold expConvergenceRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (-(1 : ℝ) / ((p : ℝ) - 1)) * ((p - 1 : ℕ) : ℝ) = -1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp
  rw [this, Real.rpow_neg_one]

theorem natCast_ainf_eq_mono_zero_C (m : ℕ) : (m : S.Ainf) = S.mono 0 (C (m : Cp)) := by
  rw [← map_natCast (algebraMap Cp S.Ainf) m]; rfl

theorem norm_choose_prime_le_inv (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    ‖((p.choose k : ℕ) : Cp)‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).dvd_choose_self hk0.ne' hkp
  rw [hm, Nat.cast_mul, norm_mul, hpC]
  calc (p : ℝ)⁻¹ * ‖(m : Cp)‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one Cp m) (by positivity)
    _ = (p : ℝ)⁻¹ := mul_one _

theorem snorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → S.Ainf)
    (hf : ∀ i ∈ s, f i ∈ tateRepresentableSubring S) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ i ∈ s, S.snorm (f i) ≤ M) :
    S.snorm (∑ i ∈ s, f i) ≤ M ∧ (∑ i ∈ s, f i) ∈ tateRepresentableSubring S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, zero_mem _⟩
    rw [Finset.sum_empty]
    exact (tate_snorm_le_qnorm S 0).trans (by rw [qnorm_zero]; exact hM)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfM i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    exact ⟨(snorm_add_le S hfa h2).trans (max_le (hfM a (Finset.mem_insert_self a s)) h1),
      add_mem hfa h2⟩

theorem snorm_one_add_pow_sub_one_eq_pow {y : S.Ainf} (hy : y ∈ tateRepresentableSubring S) (hs : expConvergenceRadius p < S.snorm y) :
    S.snorm ((1 + y) ^ p - 1) = S.snorm y ^ p := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  set s := S.snorm y with hsdef
  have hom0 : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  have hs0 : 0 < s := lt_trans hom0 hs
  set B : S.Ainf := ∑ k ∈ Finset.range q, y ^ (k + 1) * ((p.choose (k + 1) : ℕ) : S.Ainf) with hB
  have hexp : (1 + y) ^ p - 1 = y ^ p + B := by
    rw [add_comm (1 : S.Ainf) y, add_pow, Finset.sum_range_succ,
      show Finset.range p = Finset.range (q + 1) from by rw [hq], Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_self]
    rw [hB]
    ring
  set M0 : ℝ := (p : ℝ)⁻¹ * max s (s ^ q) with hM0
  have hM0nonneg : 0 ≤ M0 := mul_nonneg (by positivity) (le_max_of_le_left hs0.le)
  have hterm : ∀ k ∈ Finset.range q,
      S.snorm (y ^ (k + 1) * ((p.choose (k + 1) : ℕ) : S.Ainf)) ≤ M0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [mul_comm, natCast_ainf_eq_mono_zero_C, snorm_mono_C_mul, snorm_pow S hy (by omega)]
    have hc := norm_choose_prime_le_inv S.norm_p (k := k + 1) (by omega) (by omega)
    calc ‖((p.choose (k + 1) : ℕ) : Cp)‖ * s ^ (k + 1) ≤ (p : ℝ)⁻¹ * s ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hs0.le _)
      _ ≤ M0 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_or_gt s 1 with h1 | h1
          · exact le_max_of_le_left (pow_le_of_le_one hs0.le h1 (by omega) |>.trans (by simp))
          · exact le_max_of_le_right (pow_le_pow_right₀ h1.le (by omega))
  have hB0 := snorm_sum_le S (Finset.range q) _
    (fun k _ => mul_mem (pow_mem hy _) (natCast_mem _ _)) hM0nonneg hterm
  have hlt : M0 < s ^ p := by
    rw [hM0]
    have hpq : (p : ℝ)⁻¹ = expConvergenceRadius p ^ q := by rw [← expConvergenceRadius_pow_sub_one, hq]; rfl
    have hsp : s ^ p = s ^ q * s := by rw [hq, pow_succ]
    rcases le_total s (s ^ q) with h | h
    · rw [max_eq_right h, hsp]
      have : (p : ℝ)⁻¹ < s := by
        rw [hpq]
        calc expConvergenceRadius p ^ q ≤ expConvergenceRadius p := pow_le_of_le_one hom0.le (expConvergenceRadius_lt_one).le
              (by omega)
          _ < s := hs
      calc (p : ℝ)⁻¹ * s ^ q < s * s ^ q := mul_lt_mul_of_pos_right this (pow_pos hs0 _)
        _ = s ^ q * s := mul_comm _ _
    · rw [max_eq_left h, hsp]
      apply mul_lt_mul_of_pos_right _ hs0
      rw [hpq]
      exact pow_lt_pow_left₀ hs hom0.le (by omega)
  rw [hexp, snorm_dom S (pow_mem hy p) hB0.2, snorm_pow S hy (by omega)]
  rw [snorm_pow S hy (by omega)]
  exact lt_of_le_of_lt hB0.1 hlt

theorem snorm_lt_of_snorm_one_add_pow_sub_one_lt {y : S.Ainf} (hy : y ∈ tateRepresentableSubring S) {t : ℝ} (ht : expConvergenceRadius p < t)
    (h : S.snorm ((1 + y) ^ p - 1) < t ^ p) : S.snorm y < t := by
  by_contra hc
  push Not at hc
  have hs : expConvergenceRadius p < S.snorm y := lt_of_lt_of_le ht hc
  rw [snorm_one_add_pow_sub_one_eq_pow S hy hs] at h
  have hom0 : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  exact absurd h (not_lt.2 (pow_le_pow_left₀ (hom0.le.trans ht.le) hc p))

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
