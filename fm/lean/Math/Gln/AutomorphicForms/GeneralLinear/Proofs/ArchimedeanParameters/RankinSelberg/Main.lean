import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.PreparedVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RankinSelbergParameterTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k]

theorem levelCondition_mul_of_both {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, one_mul], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem lev_mul {n : ℕ} {S T : Set (Pl k)} {M M' : (Ad k)ˣ} {φ : G k n → ℂ} (h' : IsModulus₂ S M') (h : Lev T M φ) : Lev T (M * M') φ ∧ Lev T (M' * M) φ := by
  have key : ∀ v, ‖pv v (M * M').val‖ ≤ ‖pv v M.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h'.2.1 v)
  have a : Lev T (M * M') φ := fun y g hy => h y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => le_trans ((hy.2.2 v).2 a b) (key v)⟩⟩
  exact ⟨a, by rw [mul_comm]; exact a⟩

theorem main : ExistsPreparedFactoredVector → RankinSelbergEqualRanks → RankinSelbergUnequalRanks → LocalIntegralConvergenceFarRight → RankinSelbergForFactoredVectors := by
  intro hP hE hU hC k _ _ _ _ 𝕜 _ _ _ ι _ A μ hμ d c
  obtain ⟨n, dpos, dφ, dcu⟩ := d
  obtain ⟨m, cpos, cφ, ccu⟩ := c
  intro h ν S a b v v' κ κ' W W' Φ hν hUn hcd hcc hsa hsb hsm hsm' hF hF' hW hΦ
  change m ≤ n at h
  obtain ⟨η, M, v₁, κ₁, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hP k 𝕜 ι A ⟨n, dpos, dφ, dcu⟩ S a v 1 κ W (Or.inl rfl) hUn hcd hsa hsm hF
  obtain ⟨η', M', v₁', κ₁', q1, q2, q3, q4, q5, q6, q7, q8⟩ := hP k 𝕜 ι A ⟨m, cpos, cφ, ccu⟩ S b v' (-1) κ' W' (Or.inr rfl) hUn hcc hsb hsm' hF'
  change AdelicBoundedContinuous k n at v₁
  change AdelicBoundedContinuous k m at v₁'
  have hcont : ∀ i, Continuous (Φ i) ∧ ((m < n ∧ ∃ C, ∀ y, ‖Φ i y‖ ≤ C) ∨ HasCompactSupport (Φ i)) := by
    intro i
    rcases hΦ i with ⟨h1, h2⟩ | ⟨_, h2, h3, _⟩
    · rw [h2]; exact ⟨continuous_const, Or.inl ⟨h1, 1, fun _ => by simp⟩⟩
    · exact ⟨h2.continuous, Or.inr h3⟩
  choose σi hσi using fun i => hC 𝕜 μ hμ.1 m n h ν hν (W i) (W' i) (Φ i) (hW i).1 (hW i).2 (hcont i).1 (hcont i).2
  have hB : ∀ σ₀ : ℝ, ∃ B : ℝ, 2 < B ∧ σ₀ < B ∧ ∀ i, σi i < B := by
    intro σ₀
    refine ⟨|σ₀| + ∑ i, |σi i| + 3, ?_, ?_, fun i => ?_⟩
    · have : 0 ≤ ∑ i, |σi i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have := abs_nonneg σ₀; linarith
    · have : 0 ≤ ∑ i, |σi i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have := le_abs_self σ₀; linarith
    · have h1 : |σi i| ≤ ∑ i, |σi i| := Finset.single_le_sum (f := fun i => |σi i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have := le_abs_self (σi i); have := abs_nonneg σ₀; linarith
  have hMM := levelCondition_mul_of_both p2 q2
  rcases lt_or_eq_of_le h with hlt | heq
  · obtain ⟨H, σ₀, hH, hpr⟩ := hU k 𝕜 ι A μ hμ m n hlt ν S a b η η' (M * M') v₁ v₁' κ₁ κ₁' W W' cpos hν hUn p1 q1 hMM p3 q3
      (lev_mul q2 p4).1 (lev_mul p2 q4).2 p5 q5 p6 q6 p7 q7 (fun u hu => ⟨p8 u hu, q8 u hu⟩) hW
    obtain ⟨B, hB2, hB0, hBi⟩ := hB σ₀
    have hone : ∀ i, Φ i = fun _ => 1 := fun i => by
      rcases hΦ i with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (ne_of_lt hlt)
    have hz : ∀ i s, zetaWithLastRowTest μ ν h (W i) (W' i) (Φ i) s = ze μ ν hlt.le (W i) (W' i) s := fun i s => by
      unfold zetaWithLastRowTest ze; rw [hone i]; simp only [mul_one]
    refine ⟨H, 0, B, hH, fun Λ hΛ s hs => ⟨fun i => hσi i s (lt_trans (hBi i) hs), fun hne => ?_⟩⟩
    simp only [hz] at hne ⊢
    have e := (hpr s (lt_trans hB0 hs) hne).unique (hΛ s (lt_trans hB2 hs))
    have s1 : s - 1 ≠ 0 := by
      intro t
      have := congrArg Complex.re t
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      linarith
    rw [← e]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    field_simp
  · subst heq
    obtain ⟨H, u, σ₀, hH, hpr⟩ := hE k 𝕜 ι A μ hμ m ν S a b η η' (M * M') v₁ v₁' κ₁ κ₁' W W' Φ cpos hν hUn p1 q1 hMM p3 q3
      (lev_mul q2 p4).1 (lev_mul p2 q4).2 p5 q5 p6 q6 p7 q7 (fun u hu => ⟨p8 u hu, q8 u hu⟩) hW
      (fun i => by
        rcases hΦ i with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 (lt_irrefl _)
        · exact h2)
    obtain ⟨B, hB2, hB0, hBi⟩ := hB σ₀
    refine ⟨H, u, B, hH, fun Λ hΛ s hs => ⟨fun i => hσi i s (lt_trans (hBi i) hs), fun hne => ?_⟩⟩
    have e := (hpr s (lt_trans hB0 hs) hne).unique (hΛ s (lt_trans hB2 hs))
    have s1 : s - 1 - u * I ≠ 0 := by
      intro t
      have := congrArg Complex.re t
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub] at this
      linarith
    rw [← e]
    field_simp

end GeneralLinearForms.Proofs₂.RankinSelbergParameterTheorem
